-- Prove2me | Theorems.hex_b4.hex_f9.Thm_GaussianSobolev_cutoff_L2_convergence
-- name    : GaussianSobolev.cutoff_L2_convergence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:21.655799+00:00
-- url     : https://prove2.me/theorems/b4f99ebe-9e1f-5e79-8c7c-41a759920ec4
-- title:
--   Gaussian Sobolev: cutoff L2 convergence
-- statement:
--   The cutoff of f converges to f in L²(γ) as R → ∞.
--       This follows from dominated convergence: |f - f·χ_R|² ≤ |f|² and
--       (1-χ_R)(x) → 0 for all x as R → ∞.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L174-L328
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L174-L328

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.cutoff_L2_convergence (f : E n → ℝ) (hf : MemLp f 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R => eLpNorm (f - f * smoothCutoffR R) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by sorry
