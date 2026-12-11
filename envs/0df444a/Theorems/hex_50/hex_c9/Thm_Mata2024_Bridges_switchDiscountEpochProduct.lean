-- Prove2me | Theorems.hex_50.hex_c9.Thm_Mata2024_Bridges_switchDiscountEpochProduct
-- name    : Mata2024.Bridges.switchDiscountEpochProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.59752+00:00
-- url     : https://prove2.me/theorems/50c97b92-c34c-55e7-90c6-6c2931a6b885
-- title:
--   Switch Discount Epoch Product
-- statement:
--   Switch Discount Epoch Product. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchDiscountEpochProduct {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ n : ℕ, discount S (epoch S n ω) ω =
      Real.exp (-(∑ k ∈ Finset.range n,S.q (S.state k ω)*(S.hold k ω:ℝ))) := by sorry
