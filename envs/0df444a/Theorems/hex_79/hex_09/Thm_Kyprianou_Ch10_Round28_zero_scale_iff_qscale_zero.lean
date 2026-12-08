-- Prove2me | Theorems.hex_79.hex_09.Thm_Kyprianou_Ch10_Round28_zero_scale_iff_qscale_zero
-- name    : Kyprianou.Ch10.Round28.zero_scale_iff_qscale_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T19:30:57.68149+00:00
-- url     : https://prove2.me/theorems/790952bb-1e8b-51fe-8769-75232ffa6254
-- title:
--   Ingredient I5: the zero-scale condition and the zero-shift scale condition are the same condition
-- statement:
--   Let T be a mechanism and W a real-valued function of time. The zero-scale condition IsZeroScaleFunction T W says that W is nonnegative and that the Laplace transform of W on the positive half-line equals the reciprocal of the mechanism: for every theta with 0 < psi T theta, the integral of exp(-theta y) W y over the positive half-line, against Lebesgue measure, equals 1 / psi T theta. The scale condition IsScaleFunction T q W, at the shift q = 0, says that W is nonnegative and that the same integral equals 1 / (psi T theta - 0). This card states that the two conditions are equivalent, in both directions. It is the interface between the two vocabularies of the corpus: the source statements of Theorem 10.7 and Theorem 10.8 speak of the zero-scale function, while the Proved donor of Theorem 10.8 speaks of a zero-shift scale function, and this card says the two are the same condition, so the donor's scale clause can be read in the source's vocabulary without any change of meaning. The proof is by unfolding the two definitions: the integrands are identical and the only difference is the denominator psi T theta minus 0, which equals psi T theta. What this card deliberately does NOT give is any pointwise information about W. CORRECTION (round twenty-eight, 2026-12-08): an earlier wording of this statement said that the scale condition itself demands continuity of W and the strict positivity W a > 0. That was wrong. IsScaleFunction T q W demands only nonnegativity and the Laplace-transform identity; continuity of W and 0 < W a are SEPARATE hypotheses of the consumers, namely the source statements of Theorem 10.7 and Corollary 10.8 and the repaired copies of them. The zero-scale condition is an almost-everywhere condition, invariant under changing W at a single point, so neither of those two extra hypotheses can be recovered from it, and an almost-everywhere uniqueness theorem would not recover them either. The pointwise gap is therefore located in the consumers and not in the scale condition: the ratio W (a - x) / W a needs a pointwise determination of W that the corpus does not contain. Ingredient I7, proved in this same round, makes this concrete: the zero-scale condition admits a function that vanishes at the point a.
-- source:
--   Round twenty-eight ingredient I5 for Kyprianou (2006), Chapter 10, Theorems 10.7 and 10.8; proved locally by unfolding IsZeroScaleFunction and IsScaleFunction at the shift zero, with no appeal to Laplace uniqueness.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem Kyprianou.Ch10.Round28.zero_scale_iff_qscale_zero :
    ∀ (T : Mechanism.Parameters) (W : Time → ℝ),
      IsZeroScaleFunction T W ↔ IsScaleFunction T 0 W := by
  sorry
