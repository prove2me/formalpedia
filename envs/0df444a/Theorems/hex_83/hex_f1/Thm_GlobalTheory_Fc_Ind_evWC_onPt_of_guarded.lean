-- Prove2me | Theorems.hex_83.hex_f1.Thm_GlobalTheory_Fc_Ind_evWC_onPt_of_guarded
-- name    : GlobalTheory.Fc.Ind.evWC_onPt_of_guarded
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:28:15.924711+00:00
-- url     : https://prove2.me/theorems/83f1033a-1f36-5602-a6d7-068bb253d7aa
-- title:
--   Ind: ev WC on Pt of guarded
-- statement:
--   The Ind construction uses the ev WC on Pt of guarded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventualPointsOfRowTies.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventualPointsOfRowTies.lean#L9-L29

import Mathlib
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyHypothesesOfWorkingClassSevenDutiesStatement
import Definitions.hex_d8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualPointsOfRowTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind GlobalTheory.BigTop
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Ind

theorem GlobalTheory.Fc.Ind.evWC_onPt_of_guarded (prem : ∀ {eps : ℝ}, FamP eps → Prop) (G : PtP) (T : ℝ → ℝ → PtP)
    (h : Closed FamHyp fun Fm CH => prem Fm → ∃ C0 : ℝ, 0 ≤ C0 ∧ EvPt Fm fun x hx i p =>
      G _ (objAt Fm x hx i) _ p → ∀ C, C0 ≤ C → T C CH _ (objAt Fm x hx i) _ p)
    (𝒜 : FamClass) (σ : RawSel Part 𝒜) (hd : ∀ (eps : ℝ) (Fm : FamP eps), 𝒜 Fm → GlobalTheory.EX.DQ.Duty7 Fm)
    (hR : EvW PRows 𝒜 σ) (hG : EvW (onPt G) 𝒜 σ) : EvWC prem (fun C CH => onPt (T C CH)) 𝒜 σ := by sorry
