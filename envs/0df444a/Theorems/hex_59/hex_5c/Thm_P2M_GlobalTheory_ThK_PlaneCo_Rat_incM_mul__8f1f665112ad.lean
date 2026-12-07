-- Prove2me | Theorems.hex_59.hex_5c.Thm_P2M_GlobalTheory_ThK_PlaneCo_Rat_incM_mul__8f1f665112ad
-- name    : P2M_GlobalTheory_ThK_PlaneCo_Rat_incM_mul__8f1f665112ad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:38.394745+00:00
-- url     : https://prove2.me/theorems/595c36ec-c71b-5059-bca0-8291c8e0e8ee
-- title:
--   P2 M Global Theory Th K Plane Co Rat inc M mul  8f1f665112ad: P2 M Global Theory Th K Plane Co Rat inc M mul  8f1f665112ad
-- statement:
--   The P2 M Global Theory Th K Plane Co Rat inc M mul  8f1f665112ad construction uses the P2 M Global Theory Th K Plane Co Rat inc M mul  8f1f665112ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRationalPoints.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRationalPoints.lean#L21-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_45.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.Rat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_PlaneCo_Rat_incM_mul__8f1f665112ad {l m k : Type} [Fintype m] (A : Matrix l m E) (B : Matrix m k E) :
    incM F (A * B) = incM F A * incM F B := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«Rat».«incM_mul'» := P2M_GlobalTheory_ThK_PlaneCo_Rat_incM_mul__8f1f665112ad
