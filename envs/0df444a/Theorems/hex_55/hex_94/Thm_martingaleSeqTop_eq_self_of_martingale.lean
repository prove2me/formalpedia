-- Prove2me | Theorems.hex_55.hex_94.Thm_martingaleSeqTop_eq_self_of_martingale
-- name    : martingaleSeqTop_eq_self_of_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:05.678433+00:00
-- url     : https://prove2.me/theorems/55948af3-f7fc-5ed5-824f-9ee5f193ea26
-- title:
--   martingale Seq Top eq self of martingale
-- statement:
--   The terminal values of the martingale parts of a martingale are its terminal value on every
--   mesh.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L428-L438

import Definitions.hex_ca.hex_f7.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F008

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

theorem martingaleSeqTop_eq_self_of_martingale {ι Ω E : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hS : Martingale S 𝓕 P)
    (n : ℕ) :
    martingaleSeqTop S 𝓕 P n =ᵐ[P] S ⊤ := by sorry
