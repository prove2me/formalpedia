-- Prove2me | Theorems.hex_50.hex_d3.Thm_P2M_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omV_of__86f4bc934086
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omV_of__86f4bc934086
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:10:16.000839+00:00
-- url     : https://prove2.me/theorems/50d39d32-ddad-5f75-a7c4-500d120b15ef
-- title:
--   P2 M Formalism L2 SG Pf Nc Val Om VSt Om W om V of  86f4bc934086: P2 M Formalism L2 SG Pf Nc Val Om VSt Om W om V of  86f4bc934086
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val Om VSt Om W om V of  86f4bc934086 construction uses the P2 M Formalism L2 SG Pf Nc Val Om VSt Om W om V of  86f4bc934086 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/ValNonneg.lean#L59-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/ValNonneg.lean#L59-L75

import Mathlib
import Definitions.hex_82.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_LocalGramMatrixFrame
import Definitions.hex_d6.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_ValNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open Formalism.L2.SG.Pf.NcVal.OmVSt
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  MeasureTheory NumberField IsDedekindDomain
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem P2M_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omV_of__86f4bc934086 (hStd : OmVStd X ψ) (hLat : OmVLat X) (hSD : OmVSD X) (hUn : OmVUnram X) (hPrim : OmVPrim X u')
    (hGram : OmVGram X u') (hDet : OmVDet X u') (hScale : OmVScale X u' ψ) (hBad : OmVBadT X u' ψ)
    (hLocU : OmVLocU X ψ) : Formalism.L2.SG.Pf.NcVal.OmV X u' ψ := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«OmVSt».«OmW».«omV_of'» := P2M_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omV_of__86f4bc934086
