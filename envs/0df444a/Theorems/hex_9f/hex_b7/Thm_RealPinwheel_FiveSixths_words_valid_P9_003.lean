-- Prove2me | Theorems.hex_9f.hex_b7.Thm_RealPinwheel_FiveSixths_words_valid_P9_003
-- name    : RealPinwheel.FiveSixths.words_valid_P9_003
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T05:39:06.645401+00:00
-- url     : https://prove2.me/theorems/9fb7adc4-cd29-49d9-926c-a747da7defd9
-- title:
--   Validity of annotated word subfamily P9 4
-- statement:
--   Let $A$ be a real-period instance with 9 tasks, and let $j$ be a source word index with $223\le j<362$. If the reciprocal-period vector of $A$ belongs to this word's annotated box, then there is a valid periodic schedule whose positive period satisfies
--
--   $$L\le 1800.$$
--
--   All starting days and all positive multiplicities are included in validity. This word-validity assertion is independent of the separate density or potential domain coverage theorem.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Family P9, entries 224–362.

import Definitions.hex_e5.hex_f1.Def_RealPinwheel_FiveSixths_CodeFunctionP9
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.words_valid_P9_003 (A : Instance 9) (j : Fin 7968)
    (hlo : 223 ≤ j.val) (hhi : j.val < 362)
    (hb : codeBox (codeFunctionP9 j.val) (fun i => 1 / A.period i)) :
    ∃ (L : ℕ) (S : ℕ → Fin 9), 0 < L ∧ L ≤ 1800 ∧
      (∀ t, S (t + L) = S t) ∧ Valid A.period S := by sorry
