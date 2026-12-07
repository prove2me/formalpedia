-- Prove2me | Theorems.hex_d7.hex_6b.Thm_GlobalTheory_ThK_PlaneForm_incM_plane
-- name    : GlobalTheory.ThK.PlaneForm.incM_plane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:04.746308+00:00
-- url     : https://prove2.me/theorems/d76b47a6-392d-5be9-861a-1e0b65cd7970
-- title:
--   Plane Form: inc M plane
-- statement:
--   The Plane Form construction uses the inc M plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformSymplectic.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformSymplectic.lean#L79-L86

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneForm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneForm.incM_plane {α : Type} [Fintype α] (A : Matrix α α E) (η : E) :
    incM F (Matrix.fromBlocks A 0 0 !![0, 1; η, 0]) =
      Matrix.fromBlocks (incM F A) 0 0 !![0, 1; inclR (F := F) (AF F) η, 0] := by sorry
