-- Prove2me | Theorems.hex_d3.hex_c0.Thm_measure_tauMesh_lt_top_le
-- name    : measure_tauMesh_lt_top_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:43.877509+00:00
-- url     : https://prove2.me/theorems/d3c03b2c-2e6d-4f98-ac38-4fe728e68780
-- title:
--   measure tau Mesh lt top le
-- statement:
--   The source theorem `measure_tauMesh_lt_top_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L924-L946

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

section Estimate

section equation5

end equation5

end Estimate

theorem measure_tauMesh_lt_top_le {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
    [SigmaFiniteFiltration P 𝓕] (hs : Submartingale S 𝓕 P) (hstop : S ⊤ =ᵐ[P] 0) (n : ℕ) {c : ℝ}
    (hc : 0 < c) :
    P {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)} ≤
      ENNReal.ofReal (- ∫ ω, S ⊥ ω ∂P) / ENNReal.ofReal c := by sorry
