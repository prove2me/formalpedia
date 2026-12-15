-- Prove2me | Theorems.hex_c6.hex_39.Thm_AddCircle_liftIoc_convolution_liftIoc
-- name    : AddCircle.liftIoc_convolution_liftIoc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.387404+00:00
-- url     : https://prove2.me/theorems/c63915f0-6600-507b-b509-f3ac4d8940f8
-- title:
--   Convolution on the circle of lifted periodic functions
-- statement:
--   If $f,g$ are $T$-periodic and $L$ is a continuous bilinear map, then the convolution on $\mathbb R/T\mathbb Z$ of their lifts is the lift of $$x\mapsto\int_a^{a+T} L\big(f(y),g(x-y)\big)\,dy.$$ From the Carleson project.
--
--   **Credit.** This result and its proof come from the Carleson formalisation project (F. van Doorn et al., https://github.com/fpvandoorn/carleson, Apache 2.0), vendored at commit d72f761. It is uploaded here as a dependency of Young's convolution inequality in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/MeasureTheory/Integral/Periodic.lean#L145-L150

import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral
open scoped MeasureTheory NNReal ENNReal
open scoped Convolution
open AddCircle
variable {𝕜 E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] (L : E →L[𝕜] E' →L[𝕜] F) {f : ℝ → E} {g : ℝ → E'}
variable {T : ℝ} [hT : Fact (0 < T)] (a : ℝ)

theorem AddCircle.liftIoc_convolution_liftIoc (hf : f.Periodic T) (hg : g.Periodic T) :
    liftIoc T a f ⋆[L] liftIoc T a g = liftIoc T a fun x ↦ ∫ y in a..a+T, L (f y) (g (x - y)) := by sorry
