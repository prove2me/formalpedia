-- Prove2me | Theorems.hex_61.hex_59.Thm_integrable_stoppedValue_predictablePart_tauMesh
-- name    : integrable_stoppedValue_predictablePart_tauMesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:35.939477+00:00
-- url     : https://prove2.me/theorems/6159eef3-82f2-56af-a893-58130a1e72ad
-- title:
--   integrable stopped Value predictable Part tau Mesh
-- statement:
--   Stopping the predictable part at the bounded mesh time `τₙ(c)` preserves integrability.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L742-L751

import Definitions.hex_85.hex_1e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F009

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

theorem integrable_stoppedValue_predictablePart_tauMesh {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (n : ℕ) (c : ℝ) :
    Integrable (stoppedValue (predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P)
      (tauMesh S 𝓕 P n c)) P := by sorry
