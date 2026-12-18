-- Prove2me | Theorems.hex_4e.hex_f6.Thm_P2M_GlobalTheory_ThK_PlaneCo_planeT_smul_p__a8f92ef7ee6b
-- name    : P2M_GlobalTheory_ThK_PlaneCo_planeT_smul_p__a8f92ef7ee6b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:33:28.628641+00:00
-- url     : https://prove2.me/theorems/4ef6aedd-86e5-5eb5-b703-247697e1c538
-- title:
--   P2 M Global Theory Th K Plane Co plane T smul p  a8f92ef7ee6b: P2 M Global Theory Th K Plane Co plane T smul p  a8f92ef7ee6b
-- statement:
--   The P2 M Global Theory Th K Plane Co plane T smul p  a8f92ef7ee6b construction uses the P2 M Global Theory Th K Plane Co plane T smul p  a8f92ef7ee6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L104-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L104-L113

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransform
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_PlaneCo_planeT_smul_p__a8f92ef7ee6b (σ : E →ₐ[F] E) {n d n₁ d₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (H : Plane E n n₁)
    (H' : Plane E d d₁) (t : AE F E) (u : Matrix (Fin n) (Fin d) (AE F E)) (h : (planeT σ X W H H' u).1.1 = 0) :
    (planeT σ X W H H' (t • u)).1.1 = 0 := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«planeT_smul_p'» := P2M_GlobalTheory_ThK_PlaneCo_planeT_smul_p__a8f92ef7ee6b
