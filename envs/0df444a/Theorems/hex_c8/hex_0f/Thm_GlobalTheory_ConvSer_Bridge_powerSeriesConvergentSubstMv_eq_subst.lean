-- Prove2me | Theorems.hex_c8.hex_0f.Thm_GlobalTheory_ConvSer_Bridge_powerSeriesConvergentSubstMv_eq_subst
-- name    : GlobalTheory.ConvSer.Bridge.powerSeriesConvergentSubstMv_eq_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:59.563083+00:00
-- url     : https://prove2.me/theorems/c80f55fe-90fa-4c86-a3a0-e7c5bdf49f07
-- title:
--   Bridge: power Series Convergent Subst Mv eq subst
-- statement:
--   The Bridge construction uses the power Series Convergent Subst Mv eq subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConvergentSubstOneVariableAndFormalAgreement.lean#L101-L104

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConvergentSubstOneVariableAndFormalAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.Bridge
variable {K : Type} [NormedField K]

theorem GlobalTheory.ConvSer.Bridge.powerSeriesConvergentSubstMv_eq_subst {τ : Type} (a : MvPowerSeries τ K) (f : PowerSeries K)
    (ha : MvPowerSeries.constantCoeff a = 0) : csub1 a f = f.subst a := by sorry
