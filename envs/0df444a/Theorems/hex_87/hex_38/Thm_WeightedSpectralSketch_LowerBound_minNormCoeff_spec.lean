-- Prove2me | Theorems.hex_87.hex_38.Thm_WeightedSpectralSketch_LowerBound_minNormCoeff_spec
-- name    : WeightedSpectralSketch.LowerBound.minNormCoeff_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:07:33.776328+00:00
-- url     : https://prove2.me/theorems/8738f59b-b2d5-5c36-8d2c-0c62ecc3a78c
-- title:
--   The minimum-norm coefficient vector represents the target with squared norm equal to the leverage score
-- statement:
--   Let $(u_i)_{i\in I}$ be finitely many vectors and $v$ a vector in their span. Let $\alpha$ be the minimum-norm coefficient vector of $v$, i.e. the coefficient vector of least $\sum_i\alpha_i^2$ among all $\alpha$ with $v=\sum_i\alpha_iu_i$. Then
--   $$v=\sum_i\alpha_iu_i\qquad\text{and}\qquad \sum_i\alpha_i^2=\mathrm{lev}_v\big((u_i)\big).$$
--
--   This is the property of the minimum-norm representation (7) used for reserve-good vertices: the coefficients exist and their squared norm is the leverage score, hence at most $1$ for a reserve-good vertex.
--
--   **Formalization Note** The minimum-norm vector is the published `minNormCoeff`, defined by choice (and the zero vector when no minimizer exists); the hypothesis is that some representation exists.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, p. 15, representation (7)

import Mathlib
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage

open Matrix
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound

/-- The minimum-norm coefficient vector (7), p. 15: if `v` is representable by the vectors `U i`,
then `minNormCoeff U v` represents `v` and its squared norm equals the leverage score `lev_v(U)`. -/
theorem minNormCoeff_spec {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : ∃ c : ι → ℝ, ∑ i, c i • U i = v) :
    ∑ i, minNormCoeff U v i • U i = v ∧
      lev U v = ENNReal.ofReal (∑ i, minNormCoeff U v i ^ 2) := by sorry

end WeightedSpectralSketch.LowerBound
