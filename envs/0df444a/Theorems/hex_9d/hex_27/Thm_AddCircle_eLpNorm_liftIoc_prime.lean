-- Prove2me | Theorems.hex_9d.hex_27.Thm_AddCircle_eLpNorm_liftIoc_prime
-- name    : AddCircle.eLpNorm_liftIoc_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:58.503473+00:00
-- url     : https://prove2.me/theorems/9d27c88a-1dda-5eb2-adad-d5707bcd1ca8
-- title:
--   L^p norm of a lift to the circle
-- statement:
--   The norm of the lift of a function $f$ is equal to the norm of $f$ on that period.
--
--   **Credit.** This result and its proof come from the Carleson formalisation project (F. van Doorn et al., https://github.com/fpvandoorn/carleson, Apache 2.0), vendored at commit d72f761. It is uploaded here as a dependency of Young's convolution inequality in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/MeasureTheory/Integral/Periodic.lean#L173-L176

import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral
open scoped MeasureTheory NNReal ENNReal
open scoped Convolution
open AddCircle
variable {𝕜 B : Type*} [NormedAddCommGroup B]
variable (T : ℝ) [hT : Fact (0 < T)] (a a' : ℝ) {f : ℝ → B} (hf : AEStronglyMeasurable f)
include hf

theorem AddCircle.eLpNorm_liftIoc_prime (p : ℝ≥0∞) :
    eLpNorm (AddCircle.liftIoc T a f) p = eLpNorm f p (volume.restrict ((Set.Ioc a (a + T)))) := by sorry
