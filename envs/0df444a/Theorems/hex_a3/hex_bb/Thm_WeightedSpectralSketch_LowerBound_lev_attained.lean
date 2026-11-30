-- Prove2me | Theorems.hex_a3.hex_bb.Thm_WeightedSpectralSketch_LowerBound_lev_attained
-- name    : WeightedSpectralSketch.LowerBound.lev_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:07:32.09562+00:00
-- url     : https://prove2.me/theorems/a3bba26e-b15c-5578-b7a9-e09fb1e37e82
-- title:
--   The minimum in the leverage score is attained
-- statement:
--   Let $(u_i)_{i\in I}$ be finitely many vectors and $v$ a target vector. The leverage score is
--   $$\mathrm{lev}_v\big((u_i)\big)=\min\Big\{\sum_i c_i^2 : v=\sum_i c_iu_i\Big\},$$
--   with value $+\infty$ when $v$ is not in the span of the $u_i$.
--
--   If $v$ lies in the span, the minimum is attained: there is a coefficient vector $c$ with $v=\sum_i c_iu_i$ and $\mathrm{lev}_v((u_i))=\sum_i c_i^2$.
--
--   This justifies writing the leverage score as a minimum, as in (1) of the source, and is used whenever a proof picks a representation of minimum norm.
--
--   **Formalization Note** The leverage score is the published `lev`, an infimum in $[0,\infty]$; the conclusion states that it equals `ENNReal.ofReal` of $\sum_i c_i^2$ for some representing $c$.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, p. 8, definition (1)

import Mathlib
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage

open Matrix
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound

/-- The minimum in the leverage score (1), p. 8, is attained: if `v` is representable by the
vectors `U i`, then some representing coefficient vector `c` has `lev_v(U) = ∑ cᵢ²`. -/
theorem lev_attained {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : ∃ c : ι → ℝ, ∑ i, c i • U i = v) :
    ∃ c : ι → ℝ, ∑ i, c i • U i = v ∧ lev U v = ENNReal.ofReal (∑ i, c i ^ 2) := by sorry

end WeightedSpectralSketch.LowerBound
