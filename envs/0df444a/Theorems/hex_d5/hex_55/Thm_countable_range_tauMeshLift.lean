-- Prove2me | Theorems.hex_d5.hex_55.Thm_countable_range_tauMeshLift
-- name    : countable_range_tauMeshLift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:31:28.179059+00:00
-- url     : https://prove2.me/theorems/d555237c-35df-45b5-8db4-1563487985f9
-- title:
--   countable range tau Mesh Lift
-- statement:
--   The lifted mesh stopping time takes values in the finite mesh, hence has countable range.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L878-L885

import Definitions.hex_ba.hex_00.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F010

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

section Estimate

section equation5

end equation5

end Estimate

theorem countable_range_tauMeshLift {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) :
    (Set.range (tauMeshLift S 𝓕 P n c)).Countable := by sorry
