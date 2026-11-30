-- Prove2me | Theorems.hex_4a.hex_bb.Thm_PositivityTheory_Rg_Sw_AbsSt_HP_main
-- name    : PositivityTheory.Rg.Sw.AbsSt.HP.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:08:30.905736+00:00
-- url     : https://prove2.me/theorems/4abb3a51-561c-5b01-9b68-6b62f131f6e7
-- title:
--   HP: main
-- statement:
--   The HP construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolParam.lean#L133-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolParam.lean#L133-L148

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.HP
variable {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]

theorem PositivityTheory.Rg.Sw.AbsSt.HP.main {μ : Measure X} [IsFiniteMeasure μ] {C : Set X} (hC : IsCompact C) (hCn : μ Cᶜ = 0)
    {U : Set ℂ} (hU : IsOpen U) : ∀ (r : ℕ) (F : X → ℂ → ℂ), ContinuousOn (fun y : X × ℂ => F y.1 y.2) (C ×ˢ U) →
      (∀ x ∈ C, DifferentiableOn ℂ (F x) U) →
      ∀ z ∈ U, iteratedDeriv r (fun z => ∫ x, F x z ∂μ) z = ∫ x, iteratedDeriv r (F x) z ∂μ := by sorry
