-- Prove2me | Theorems.hex_6f.hex_7b.Thm_P2M_GlobalTheory_ThK_PlaneCo_symp_zero_right__9ca78dabe855
-- name    : P2M_GlobalTheory_ThK_PlaneCo_symp_zero_right__9ca78dabe855
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:31:02.047609+00:00
-- url     : https://prove2.me/theorems/6f7bbd97-837b-5241-a2fb-c7e5160e798e
-- title:
--   P2 M Global Theory Th K Plane Co symp zero right  9ca78dabe855: P2 M Global Theory Th K Plane Co symp zero right  9ca78dabe855
-- statement:
--   The P2 M Global Theory Th K Plane Co symp zero right  9ca78dabe855 construction uses the P2 M Global Theory Th K Plane Co symp zero right  9ca78dabe855 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L52-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransform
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β : Type} [Fintype α] [Fintype β]

theorem P2M_GlobalTheory_ThK_PlaneCo_symp_zero_right__9ca78dabe855 (ξ : S) (JA : Matrix α α S) (JB : Matrix β β S) (x : Matrix α β S) :
    symp c ξ JA JB x 0 = 0 := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«symp_zero_right'» := P2M_GlobalTheory_ThK_PlaneCo_symp_zero_right__9ca78dabe855
