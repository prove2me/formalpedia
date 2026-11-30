-- Prove2me | Theorems.hex_81.hex_83.Thm_GaussianSobolev_clm_zero_of_vanishes_inward
-- name    : GaussianSobolev.clm_zero_of_vanishes_inward
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:32.637844+00:00
-- url     : https://prove2.me/theorems/818374f9-7481-5fcc-b5f2-d6a92fdfd939
-- title:
--   Gaussian Sobolev: clm zero of vanishes inward
-- statement:
--   A continuous linear map E n →L[ℝ] ℝ is zero if it vanishes on x and all w ⊥ x.
--
--       Proof: decompose any v = ax + w where w ⊥ x, then L(v) = aL(x) + L(w) = 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L669-L686
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L669-L686

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.clm_zero_of_vanishes_inward {x : E n} (hx_ne : x ≠ 0)
    (L : E n →L[ℝ] ℝ) (hL_x : L x = 0)
    (hL_perp : ∀ w, @inner ℝ (E n) _ x w = 0 → L w = 0) :
    L = 0 := by sorry
