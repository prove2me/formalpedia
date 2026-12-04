-- Prove2me | Theorems.hex_80.hex_c6.Thm_DynStrings_Supplement_multiply_shift_wordram
-- name    : DynStrings.Supplement.multiply_shift_wordram
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T23:03:04.349304+00:00
-- url     : https://prove2.me/theorems/80c6cdd3-42a2-5b31-aa38-58cdcd43ec23
-- title:
--   Fact A.5 — Multiply-shift collision bound and Word-RAM routing
-- statement:
--   For two distinct keys fitting in a word of width w, the fraction of odd multiplier seeds that route both keys to the same bucket is at most 2/m, where m is a power of two between two and the number of possible words. The stated three-instruction Word-RAM program returns the exact multiply-shift bucket and leaves the heap and coin cursor unchanged.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.5, p. 62, Fact A.5 (Dietzfelbinger et al.). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_fc.hex_79.Def_DynStrings_Supplement_MultiplyShift

open DynStrings.Supplement

theorem DynStrings.Supplement.multiply_shift_wordram :
    (∀ (w b x y : ℕ) (hb : 1 ≤ b) (hbw : b ≤ w)
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hneq : x ≠ y),
    (Fintype.card {a : Fin (2 ^ (w - 1)) //
      multiplyShiftBucket w b a x = multiplyShiftBucket w b a y} : ℝ) /
      (2 ^ (w - 1) : ℕ) ≤ 2 / (2 ^ b : ℕ)) ∧
    (∀ (w b x : ℕ) (hb : 1 ≤ b) (hbw : b ≤ w) (hx : x < 2 ^ w)
    (a : Fin (2 ^ (w - 1))) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w),
    let start := ((m.setReg 0 (.word (BitVec.ofNat w x))).setReg 1
      (.word (BitVec.ofNat w (2 * (a : ℕ) + 1)))).setReg 2 (.word (BitVec.ofNat w (w - b)))
    let f := run junk multiplyShiftCode ω ⟨0, start, .running⟩ 3
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (multiplyShiftBucket w b a x)) ∧
      f.mem.heap = m.heap ∧ f.mem.coin = m.coin ∧ f.mem.next = m.next) := by sorry
