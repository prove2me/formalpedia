-- Prove2me | Theorems.hex_d9.hex_db.Thm_MeasureTheory_Submartingale_integrableOn_const_tauMesh_lt_top
-- name    : MeasureTheory.Submartingale.integrableOn_const_tauMesh_lt_top
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:54:26.577761+00:00
-- url     : https://prove2.me/theorems/d9db62ba-000f-49d6-b489-57fb7774e13b
-- title:
--   Measure Theory Submartingale: integrable On const tau Mesh lt top
-- statement:
--   The source theorem `MeasureTheory.Submartingale.integrableOn_const_tauMesh_lt_top` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L679-L689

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

theorem MeasureTheory.Submartingale.integrableOn_const_tauMesh_lt_top {ι Ω : Type*}
    [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
    (hs : Submartingale S 𝓕 P) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun _ : Ω => c) {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)} P := by sorry
