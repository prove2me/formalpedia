-- Prove2me | Theorems.hex_94.hex_50.Thm_P2M_GlobalTheory_ThK_PlaneCo_Rat_cA_inclR__b57ebf128c17
-- name    : P2M_GlobalTheory_ThK_PlaneCo_Rat_cA_inclR__b57ebf128c17
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:03.44629+00:00
-- url     : https://prove2.me/theorems/945059ab-b6b3-5c75-85e5-48d57aa649eb
-- title:
--   P2 M Global Theory Th K Plane Co Rat c A incl R  b57ebf128c17: P2 M Global Theory Th K Plane Co Rat c A incl R  b57ebf128c17
-- statement:
--   The P2 M Global Theory Th K Plane Co Rat c A incl R  b57ebf128c17 construction uses the P2 M Global Theory Th K Plane Co Rat c A incl R  b57ebf128c17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRationalPoints.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRationalPoints.lean#L30-L30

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

theorem P2M_GlobalTheory_ThK_PlaneCo_Rat_cA_inclR__b57ebf128c17 (σ : E →ₐ[F] E) (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«Rat».«cA_inclR'» := P2M_GlobalTheory_ThK_PlaneCo_Rat_cA_inclR__b57ebf128c17
