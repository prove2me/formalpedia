-- Prove2me | Theorems.hex_cc.hex_e1.Thm_martingaleSeqTop_eq_neg_predictableSeqTop
-- name    : martingaleSeqTop_eq_neg_predictableSeqTop
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:10.26705+00:00
-- url     : https://prove2.me/theorems/cce1cea7-774e-4797-a5ee-d8fb47a998ea
-- title:
--   martingale Seq Top eq neg predictable Seq Top
-- statement:
--   The source theorem `martingaleSeqTop_eq_neg_predictableSeqTop` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L440-L450

import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007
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

theorem martingaleSeqTop_eq_neg_predictableSeqTop {ι Ω E : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ι → Ω → E} (𝓕 : Filtration ι mΩ) (hstop : S ⊤ =ᶠ[ae P] 0)
    (n : ℕ) :
    martingaleSeqTop S 𝓕 P n =ᶠ[ae P] -predictableSeqTop S 𝓕 P n := by sorry
