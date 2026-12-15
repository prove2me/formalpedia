-- Prove2me | Theorems.hex_bb.hex_e3.Thm_MeasureTheory_AEStronglyMeasurable_liftIoc
-- name    : MeasureTheory.AEStronglyMeasurable.liftIoc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:56.843478+00:00
-- url     : https://prove2.me/theorems/bbe39c9a-3915-545f-a186-a5da17da6c70
-- title:
--   Lifting to the circle preserves a.e.-strong measurability
-- statement:
--   If $f:\mathbb R\to E$ is a.e.-strongly measurable, then its lift $\mathrm{liftIoc}_{T,a} f$ to the circle $\mathbb R/T\mathbb Z$ (using the fundamental domain $(a,a+T]$) is a.e.-strongly measurable. From the Carleson project.
--
--   **Credit.** This result and its proof come from the Carleson formalisation project (F. van Doorn et al., https://github.com/fpvandoorn/carleson, Apache 2.0), vendored at commit d72f761. It is uploaded here as a dependency of Young's convolution inequality in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/MeasureTheory/Integral/Periodic.lean#L82-L85

import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral
open scoped MeasureTheory NNReal ENNReal
open scoped Convolution
open MeasureTheory
open AddCircle
variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}

theorem MeasureTheory.AEStronglyMeasurable.liftIoc [TopologicalSpace E]
    (hf : AEStronglyMeasurable f) : AEStronglyMeasurable (liftIoc T a f) := by sorry
