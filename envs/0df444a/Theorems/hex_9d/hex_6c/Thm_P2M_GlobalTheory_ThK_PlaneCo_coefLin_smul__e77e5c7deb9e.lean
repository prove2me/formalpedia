-- Prove2me | Theorems.hex_9d.hex_6c.Thm_P2M_GlobalTheory_ThK_PlaneCo_coefLin_smul__e77e5c7deb9e
-- name    : P2M_GlobalTheory_ThK_PlaneCo_coefLin_smul__e77e5c7deb9e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:31:03.646638+00:00
-- url     : https://prove2.me/theorems/9d6c1a6d-1e70-5a2f-9584-f5e4846c9ddf
-- title:
--   P2 M Global Theory Th K Plane Co coef Lin smul  e77e5c7deb9e: P2 M Global Theory Th K Plane Co coef Lin smul  e77e5c7deb9e
-- statement:
--   The P2 M Global Theory Th K Plane Co coef Lin smul  e77e5c7deb9e construction uses the P2 M Global Theory Th K Plane Co coef Lin smul  e77e5c7deb9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L78-L80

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

theorem P2M_GlobalTheory_ThK_PlaneCo_coefLin_smul__e77e5c7deb9e {n d n₁ d₁ : ℕ} (H : Plane E n n₁) (H' : Plane E d d₁) (t : AE F E)
    (u : Matrix (Fin n) (Fin d) (AE F E)) : coefLin H H' (t • u) = t • coefLin H H' u := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«coefLin_smul'» := P2M_GlobalTheory_ThK_PlaneCo_coefLin_smul__e77e5c7deb9e
