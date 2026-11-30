-- Prove2me | Theorems.hex_75.hex_cf.Thm_stoppedValue_predictablePart_tauMesh_le
-- name    : stoppedValue_predictablePart_tauMesh_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:59:05.084857+00:00
-- url     : https://prove2.me/theorems/75cfd0b4-470b-42c6-9346-b98471746838
-- title:
--   stopped Value predictable Part tau Mesh le
-- statement:
--   The source theorem `stoppedValue_predictablePart_tauMesh_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L521-L537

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

theorem stoppedValue_predictablePart_tauMesh_le {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    stoppedValue (predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P)
      (tauMesh S 𝓕 P n c) ≤ fun _ ↦ c := by sorry
