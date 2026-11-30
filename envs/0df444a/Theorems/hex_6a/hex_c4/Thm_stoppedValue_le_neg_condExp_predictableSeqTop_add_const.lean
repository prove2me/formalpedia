-- Prove2me | Theorems.hex_6a.hex_c4.Thm_stoppedValue_le_neg_condExp_predictableSeqTop_add_const
-- name    : stoppedValue_le_neg_condExp_predictableSeqTop_add_const
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:59:15.162322+00:00
-- url     : https://prove2.me/theorems/6ac4525e-efed-47bf-bae5-88e32fb6f4e8
-- title:
--   stopped Value le neg cond Exp predictable Seq Top add const
-- statement:
--   The source theorem `stoppedValue_le_neg_condExp_predictableSeqTop_add_const` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L638-L651

import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007
import Definitions.hex_85.hex_1e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F009
import Definitions.hex_ba.hex_e5.Def_SourceProof_a96b4a811dd32214c795ee24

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

theorem stoppedValue_le_neg_condExp_predictableSeqTop_add_const {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι]
    [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ}
    (hstop : S ⊤ =ᶠ[ae P] 0)
    (𝓕 : Filtration ι mΩ) (n : ℕ) [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) {c : ℝ} (hc : 0 ≤ c) :
    stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n c) ≤ᵐ[P]
      -P[predictableSeqTop S 𝓕 P n | (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n c).measurableSpace] +
      (fun _ => c) := by sorry
