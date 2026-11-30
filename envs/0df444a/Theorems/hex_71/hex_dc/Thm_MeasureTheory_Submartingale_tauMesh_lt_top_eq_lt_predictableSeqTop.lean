-- Prove2me | Theorems.hex_71.hex_dc.Thm_MeasureTheory_Submartingale_tauMesh_lt_top_eq_lt_predictableSeqTop
-- name    : MeasureTheory.Submartingale.tauMesh_lt_top_eq_lt_predictableSeqTop
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:54:20.234885+00:00
-- url     : https://prove2.me/theorems/71dc12c4-1cfa-4fea-95be-bf706383d96a
-- title:
--   Measure Theory Submartingale: tau Mesh lt top eq lt predictable Seq Top
-- statement:
--   The source theorem `MeasureTheory.Submartingale.tauMesh_lt_top_eq_lt_predictableSeqTop` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L653-L677

import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007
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

theorem MeasureTheory.Submartingale.tauMesh_lt_top_eq_lt_predictableSeqTop {ι Ω : Type*}
    [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
    (hs : Submartingale S 𝓕 P) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)} =ᵐ[P] {ω | c < predictableSeqTop S 𝓕 P n ω} := by sorry
