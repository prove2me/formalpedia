-- Prove2me | Theorems.hex_d9.hex_f0.Thm_P2M_Formalism_L2_SG_Pf_NcVal_TrW_oev_smul__6135d5158f2d
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_TrW_oev_smul__6135d5158f2d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:50.593524+00:00
-- url     : https://prove2.me/theorems/d9f0b8c0-a6e3-5658-a227-193e13524378
-- title:
--   P2 M Formalism L2 SG Pf Nc Val Tr W oev smul  6135d5158f2d: P2 M Formalism L2 SG Pf Nc Val Tr W oev smul  6135d5158f2d
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val Tr W oev smul  6135d5158f2d construction uses the P2 M Formalism L2 SG Pf Nc Val Tr W oev smul  6135d5158f2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcValVolOrdTr.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcValVolOrdTr.lean#L55-L61

import Mathlib
import Definitions.hex_d5.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ContinuousTrESymm
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
import Definitions.hex_ec.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdTr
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
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.TrW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcVal_TrW_oev_smul__6135d5158f2d {c : Fv F v} (hc : c ∈ v.adicCompletionIntegers F) {x : Fv F v ⊗[F] E}
    (hx : x ∈ OEv (E := E) v) : c • x ∈ OEv (E := E) v := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«TrW».«oev_smul'» := P2M_Formalism_L2_SG_Pf_NcVal_TrW_oev_smul__6135d5158f2d
