-- Prove2me | Theorems.hex_a9.hex_58.Thm_P2M_GlobalTheory_ThK_PlaneForm_trace_bE_bE__86859c54da16
-- name    : P2M_GlobalTheory_ThK_PlaneForm_trace_bE_bE__86859c54da16
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:54.491081+00:00
-- url     : https://prove2.me/theorems/a958b526-047a-5073-861b-6c444a907c5d
-- title:
--   P2 M Global Theory Th K Plane Form trace b E b E  86859c54da16: P2 M Global Theory Th K Plane Form trace b E b E  86859c54da16
-- statement:
--   The P2 M Global Theory Th K Plane Form trace b E b E  86859c54da16 construction uses the P2 M Global Theory Th K Plane Form trace b E b E  86859c54da16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformSymplectic.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformSymplectic.lean#L14-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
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

theorem P2M_GlobalTheory_ThK_PlaneForm_trace_bE_bE__86859c54da16 (i j : Fin (Module.finrank F E)) :
    Algebra.trace F E (bE F E i * bE' F E j) = if i = j then 1 else 0 := by sorry

alias «GlobalTheory».«ThK».«PlaneForm».«trace_bE_bE'» := P2M_GlobalTheory_ThK_PlaneForm_trace_bE_bE__86859c54da16
