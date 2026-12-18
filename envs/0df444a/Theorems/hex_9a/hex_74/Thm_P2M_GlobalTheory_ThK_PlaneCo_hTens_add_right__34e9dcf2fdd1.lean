-- Prove2me | Theorems.hex_9a.hex_74.Thm_P2M_GlobalTheory_ThK_PlaneCo_hTens_add_right__34e9dcf2fdd1
-- name    : P2M_GlobalTheory_ThK_PlaneCo_hTens_add_right__34e9dcf2fdd1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:34:39.784584+00:00
-- url     : https://prove2.me/theorems/9a747579-111c-596a-9b6e-e0b275eceea7
-- title:
--   P2 M Global Theory Th K Plane Co h Tens add right  34e9dcf2fdd1: P2 M Global Theory Th K Plane Co h Tens add right  34e9dcf2fdd1
-- statement:
--   The P2 M Global Theory Th K Plane Co h Tens add right  34e9dcf2fdd1 construction uses the P2 M Global Theory Th K Plane Co h Tens add right  34e9dcf2fdd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L34-L36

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

theorem P2M_GlobalTheory_ThK_PlaneCo_hTens_add_right__34e9dcf2fdd1 (JA : Matrix α α S) (JB : Matrix β β S) (x y y' : Matrix α β S) :
    hTens c JA JB x (y + y') = hTens c JA JB x y + hTens c JA JB x y' := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«hTens_add_right'» := P2M_GlobalTheory_ThK_PlaneCo_hTens_add_right__34e9dcf2fdd1
