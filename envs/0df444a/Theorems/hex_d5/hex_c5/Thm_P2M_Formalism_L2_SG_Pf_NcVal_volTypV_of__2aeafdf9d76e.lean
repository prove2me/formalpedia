-- Prove2me | Theorems.hex_d5.hex_c5.Thm_P2M_Formalism_L2_SG_Pf_NcVal_volTypV_of__2aeafdf9d76e
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_volTypV_of__2aeafdf9d76e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:17.248078+00:00
-- url     : https://prove2.me/theorems/d5c52cf8-830a-533b-b8a4-31855adb2f19
-- title:
--   P2 M Formalism L2 SG Pf Nc Val vol Typ V of  2aeafdf9d76e: P2 M Formalism L2 SG Pf Nc Val vol Typ V of  2aeafdf9d76e
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val vol Typ V of  2aeafdf9d76e construction uses the P2 M Formalism L2 SG Pf Nc Val vol Typ V of  2aeafdf9d76e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolumeDeepCongruenceOfFubini.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolumeDeepCongruenceOfFubini.lean#L77-L81

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTSt
import Definitions.hex_5e.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolumeDeepCongruenceOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.LocVol Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem P2M_Formalism_L2_SG_Pf_NcVal_volTypV_of__2aeafdf9d76e (h : VolUHyp X u u' ψ → ∀ v, TypAt X v → VolTZZAt X u u' ψ v ∧ VolumeDeepCongruenceSubgroup X ψ v) :
    VolTypV X u u' ψ := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«volTypV_of'» := P2M_Formalism_L2_SG_Pf_NcVal_volTypV_of__2aeafdf9d76e
