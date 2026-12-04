-- Prove2me | Theorems.hex_a3.hex_e4.Thm_CatalanHashing_Dynamic_word_erasure_code
-- name    : CatalanHashing.Dynamic.word_erasure_code
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T15:20:16.34562+00:00
-- url     : https://prove2.me/theorems/a3e405fc-ea64-59d6-934b-0a6bd79699e9
-- title:
--   Recover a word vector from any half of its indexed erasure-code symbols
-- statement:
--   A vector of s words admits a length-2s encoding over the same word alphabet when the field has at least 2s elements. A single decoder recovers the input from any s surviving indexed symbols. The surviving positions may be chosen after the codeword is generated.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, §5.1 and Appendix C. https://arxiv.org/html/2611.05235v1#S5.SS1

import Definitions.hex_79.hex_0f.Def_CatalanHashing_Dynamic_ResidentSeed
open Polynomial

namespace CatalanHashing.Dynamic

/-- Half of the symbols of a doubled word code suffice to recover the input. -/
theorem word_erasure_code {w s : ℕ} (hw : 0<w) (fieldSize : 2*s ≤ 2^w) :
    ∃ encode : (Fin s → Word w) → Fin (2*s) → Word w,
    ∃ decode : (Fin (2*s) → Option (Word w)) → Option (Fin s → Word w),
      ∀ (v : Fin s → Word w) (cells : Fin (2*s) → Option (Word w)),
        (∀ i a, cells i=some a → a=encode v i) →
        s ≤ (Finset.univ.filter fun i => (cells i).isSome).card →
        decode cells=some v := by sorry

end CatalanHashing.Dynamic
