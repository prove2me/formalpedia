-- Prove2me | Theorems.hex_55.hex_e3.Thm_DynStrings_Supplement_lazy_array_wordram
-- name    : DynStrings.Supplement.lazy_array_wordram
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T22:18:38.184436+00:00
-- url     : https://prove2.me/theorems/55e38883-af6e-53bd-abd6-205713c9ab0d
-- title:
--   Appendix A.1 — Lazily initialized Word-RAM arrays
-- statement:
--   For every word width at least two and every capacity $m$ fitting in one word, the sparse-set array supports creation in 17 instructions, reading in at most 20, writing in at most 24, and destruction in 13. The representation occupies $3m+11$ words, counting one overhead word for each allocated block. Creation leaves every index reading as the default. A write changes exactly one entry and maintains the representation invariant. A read preserves the heap and returns the designated entry. Destruction releases precisely the five array blocks. These guarantees hold for arbitrary uninitialized memory contents.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.1, p. 59. Theorem 6.1 dictionary subroutine. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_ec.hex_7f.Def_DynStrings_Supplement_SparseArray

open DynStrings.Supplement

theorem DynStrings.Supplement.lazy_array_wordram :
    (∀ {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (cap : BitVec w) (fallback : Val w),
    let c : Config w := ⟨0, (m.setReg 0 (.word cap)).setReg 1 fallback, .running⟩
    let f := run junk sparseCreate ω c 17
    f.status = .halted ∧ f.mem.regs 0 = .ptr m.next ∧
      f.mem.next = m.next + 5 ∧ f.mem.coin = m.coin ∧
      (∀ j, j < m.next ∨ m.next + 5 ≤ j → f.mem.heap j = m.heap j) ∧
      ∃ A : SparseArray f.mem m.next cap fallback,
        A.Writable ∧ A.Packed ∧ A.count = 0 ∧
        (∀ i, A.valueAt i = fallback) ∧
        A.descriptor.size + A.metadata.size + A.values.size + A.dense.size + A.reverse.size + 5 =
          11 + 3 * cap.toNat) ∧
    (∀ {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap i : BitVec w) (fallback : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable) (hi : i.toNat < cap.toNat),
    let c : Config w := ⟨0, (m.setReg 0 (.ptr root)).setReg 1 (.word i), .running⟩
    let f := run junk sparseRead ω c 20
    f.status = .halted ∧ f.mem.regs 0 = A.valueAt i ∧ f.mem.heap = m.heap ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin) ∧
    (∀ {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap i : BitVec w) (fallback v : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable) (hpck : A.Packed)
    (hi : i.toNat < cap.toNat),
    let c : Config w :=
      ⟨0, ((m.setReg 0 (.ptr root)).setReg 1 (.word i)).setReg 2 v, .running⟩
    let f := run junk sparseWrite ω c 24
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ A' : SparseArray f.mem root cap fallback, A'.Writable ∧ A'.Packed ∧
        (∀ j, A'.valueAt j = if j = i then v else A.valueAt j) ∧
        (∀ b, b ≠ root → b ≠ A.valueAddr → b ≠ A.denseAddr → b ≠ A.reverseAddr →
          f.mem.heap b = m.heap b)) ∧
    (∀ {w : ℕ} (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w)
    (ω : Coins) (m : Mem w) (root : ℕ) (cap : BitVec w) (fallback : Val w)
    (A : SparseArray m root cap fallback) (hA : A.Writable),
    let c : Config w := ⟨0, m.setReg 0 (.ptr root), .running⟩
    let f := run junk sparseDestroy ω c 13
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∀ j, f.mem.heap j =
        if j ∈ [root, A.metaAddr, A.valueAddr, A.denseAddr, A.reverseAddr]
        then none else m.heap j) := by sorry
