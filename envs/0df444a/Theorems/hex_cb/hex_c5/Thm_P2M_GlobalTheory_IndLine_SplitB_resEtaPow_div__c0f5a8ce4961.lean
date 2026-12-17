-- Prove2me | Theorems.hex_cb.hex_c5.Thm_P2M_GlobalTheory_IndLine_SplitB_resEtaPow_div__c0f5a8ce4961
-- name    : P2M_GlobalTheory_IndLine_SplitB_resEtaPow_div__c0f5a8ce4961
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:17:11.98571+00:00
-- url     : https://prove2.me/theorems/cbc5aaee-ccdb-547f-b89e-559156314821
-- title:
--   P2 M Global Theory Ind Line Split B res Eta Pow div  c0f5a8ce4961: P2 M Global Theory Ind Line Split B res Eta Pow div  c0f5a8ce4961
-- statement:
--   The P2 M Global Theory Ind Line Split B res Eta Pow div  c0f5a8ce4961 construction uses the P2 M Global Theory Ind Line Split B res Eta Pow div  c0f5a8ce4961 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigBIntegral.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigBIntegral.lean#L35-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_df.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalInducedSpaceIsoStatement
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentityStatement
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUniqueStatement
import Definitions.hex_64.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBIntegral
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.SplitB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_IndLine_SplitB_resEtaPow_div__c0f5a8ce4961 {K : Subgroup (AF F)ˣ} {χ χ' : Chr F E}
    {m m' : ℕ} (h : ResEtaPow K χ m) (h' : ResEtaPow K χ' m') : ResEtaPow K (χ / χ') (m + m') := by sorry

alias «GlobalTheory».«IndLine».«SplitB».«resEtaPow_div'» := P2M_GlobalTheory_IndLine_SplitB_resEtaPow_div__c0f5a8ce4961
