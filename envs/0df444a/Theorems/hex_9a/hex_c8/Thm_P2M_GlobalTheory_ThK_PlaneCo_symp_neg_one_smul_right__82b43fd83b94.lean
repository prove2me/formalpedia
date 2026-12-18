-- Prove2me | Theorems.hex_9a.hex_c8.Thm_P2M_GlobalTheory_ThK_PlaneCo_symp_neg_one_smul_right__82b43fd83b94
-- name    : P2M_GlobalTheory_ThK_PlaneCo_symp_neg_one_smul_right__82b43fd83b94
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:36:44.363383+00:00
-- url     : https://prove2.me/theorems/9ac8ace2-fe97-5723-ac50-c17bae0054ab
-- title:
--   P2 M Global Theory Th K Plane Co symp neg one smul right  82b43fd83b94: P2 M Global Theory Th K Plane Co symp neg one smul right  82b43fd83b94
-- statement:
--   The P2 M Global Theory Th K Plane Co symp neg one smul right  82b43fd83b94 construction uses the P2 M Global Theory Th K Plane Co symp neg one smul right  82b43fd83b94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L68-L70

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

theorem P2M_GlobalTheory_ThK_PlaneCo_symp_neg_one_smul_right__82b43fd83b94 (t : S) (JA : Matrix α α S) (JB : Matrix β β S) (x y : Matrix α β S) :
    symp c (-1) JA JB x (t • y) = symp c (-1) JA JB (c t • x) y := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«symp_neg_one_smul_right'» := P2M_GlobalTheory_ThK_PlaneCo_symp_neg_one_smul_right__82b43fd83b94
