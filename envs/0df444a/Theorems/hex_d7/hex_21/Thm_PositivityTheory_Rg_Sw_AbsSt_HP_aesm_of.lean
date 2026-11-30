-- Prove2me | Theorems.hex_d7.hex_21.Thm_PositivityTheory_Rg_Sw_AbsSt_HP_aesm_of
-- name    : PositivityTheory.Rg.Sw.AbsSt.HP.aesm_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:12:17.837005+00:00
-- url     : https://prove2.me/theorems/d7218ff8-8d29-529f-9cd1-e13b3bf19b51
-- title:
--   HP: aesm of
-- statement:
--   The HP construction uses the aesm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolParam.lean#L81-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolParam.lean#L81-L98

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.Rg.Sw.AbsSt.HP.aesm_of {μ : Measure X} {C : Set X} (hC : IsCompact C) (hCn : μ Cᶜ = 0) {f : X → ℂ}
    (hf : ContinuousOn f C) : AEStronglyMeasurable f μ := by sorry
