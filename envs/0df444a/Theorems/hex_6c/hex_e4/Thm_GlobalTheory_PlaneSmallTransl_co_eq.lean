-- Prove2me | Theorems.hex_6c.hex_e4.Thm_GlobalTheory_PlaneSmallTransl_co_eq
-- name    : GlobalTheory.PlaneSmallTransl.co_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:09:32.190958+00:00
-- url     : https://prove2.me/theorems/6ce47ffe-5692-54c6-ab7b-5b280563237e
-- title:
--   Plane Small Transl: co eq
-- statement:
--   The Plane Small Transl construction uses the co eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleFourthForm.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleFourthForm.lean#L32-L38

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalLiftSurjective
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleHypothesisFormStatement
import Definitions.hex_96.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFourthForm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
noncomputable section
open GlobalTheory GlobalTheory.PlaneSmallTransl
open Matrix GlobalTheory.IsoCoord GlobalTheory.PlaneBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}

theorem GlobalTheory.PlaneSmallTransl.co_eq {R : Type} [Field R] {n m d e : ℕ} (P A : Matrix (Fin n) (Fin n) R) (Q C : Matrix (Fin d) (Fin d) R)
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (I : Matrix (Fin n) (Fin m) R) (I' : Matrix (Fin d) (Fin e) R)
    (z : Matrix (Fin m) (Fin e) R) :
    -(A * (I * z * I'ᵀ) * Cᵀ) = Pᵀ⁻¹ * (-((Pᵀ * A * I) * z * (Qᵀ * C * I')ᵀ)) * Q⁻¹ := by sorry
