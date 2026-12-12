-- Prove2me | Theorems.hex_c4.hex_39.Thm_GlobalTheory_Fc_Ind_evWC_fun_of_fun0Fit
-- name    : GlobalTheory.Fc.Ind.evWC_fun_of_fun0Fit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:22:19.771865+00:00
-- url     : https://prove2.me/theorems/c439c23f-aa3a-5ca6-94c7-ad36e7e8625a
-- title:
--   Ind: ev WC fun of fun0 Fit
-- statement:
--   The Ind construction uses the ev WC fun of fun0 Fit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventualFunctionGridLarge.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventualFunctionGridLarge.lean#L10-L17

import Mathlib
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_09.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualPointsOfRowTiesStatement
import Definitions.hex_c4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualFunctionGridLarge
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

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

theorem GlobalTheory.Fc.Ind.evWC_fun_of_fun0Fit : ∀ Fld : GlobalTheory.BigTop.Fun.FldT, GlobalTheory.BigTop.Fun.Fun0Fit @Fld → ∃ CF0 : ℝ, ∀ CF, CF0 ≤ CF → ∀ (𝒜 : FamClass) (σ : RawSel Part 𝒜), (∀ (eps : ℝ) (Fm : FamP eps), 𝒜 Fm → GlobalTheory.EX.DQ.Duty7 Fm) → EvW PRows 𝒜 σ → EvW (fun _ _ _ b => GlobalTheory.BigTop.Fun.HasGrid @Fld b.pt CF) 𝒜 σ → EvWC (fun Fm => DIVinN Fm) FUN 𝒜 σ := by sorry
