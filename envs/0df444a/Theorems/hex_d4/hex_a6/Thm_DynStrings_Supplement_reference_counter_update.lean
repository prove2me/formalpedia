-- Prove2me | Theorems.hex_d4.hex_a6.Thm_DynStrings_Supplement_reference_counter_update
-- name    : DynStrings.Supplement.reference_counter_update
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T17:35:44.765251+00:00
-- url     : https://prove2.me/theorems/d4a61842-b6fd-5d33-8527-20c20078aaa7
-- title:
--   Exact retain and release for a four-word reference counter
-- statement:
--   For a writable block holding a four-word reference count, release takes at most 39 Word-RAM instructions and subtracts one from a positive count. Its zero flag is set exactly when the old count was one. Retain takes at most 57 instructions and adds one when the result fits in four words. Both preserve the allocator, the coin cursor, every other heap block, and the other cells of the counter block.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 7.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_5d.hex_be.Def_DynStrings_Supplement_ReferenceCounter

open DynStrings.Supplement

theorem DynStrings.Supplement.reference_counter_update :
    ∀ {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
      (entry : ℕ) (B : Block w) (a b c d : BitVec w),
      2 ≤ w → 4 ≤ B.size → B.callerOwned = false → m.heap entry = some B → m.regs 8 = .ptr entry →
      B.data 0 = .word a → B.data 1 = .word b → B.data 2 = .word c → B.data 3 = .word d →
      (0 < referenceCountValue a b c d →
        let out := run junk releaseReferenceCount ω ⟨0, m, .running⟩ 39
        out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
          (∀ j, j ≠ entry → out.mem.heap j = m.heap j) ∧
          out.mem.regs 5 = .word (if referenceCountValue a b c d = 1 then 1 else 0) ∧
          ∃ a' b' c' d', out.mem.heap entry = some (writeReferenceDigits B (.word a') (.word b') (.word c') (.word d')) ∧
            referenceCountValue a' b' c' d' = referenceCountValue a b c d - 1) ∧
      (referenceCountValue a b c d < (2 ^ w) ^ 4 - 1 →
        let out := run junk retainReferenceCount ω ⟨0, m, .running⟩ 57
        out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
          (∀ j, j ≠ entry → out.mem.heap j = m.heap j) ∧
          ∃ a' b' c' d', out.mem.heap entry = some (writeReferenceDigits B (.word a') (.word b') (.word c') (.word d')) ∧
            referenceCountValue a' b' c' d' = referenceCountValue a b c d + 1) := by
  sorry
