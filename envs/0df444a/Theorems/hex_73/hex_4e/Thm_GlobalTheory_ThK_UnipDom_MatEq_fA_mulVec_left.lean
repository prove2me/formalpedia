-- Prove2me | Theorems.hex_73.hex_4e.Thm_GlobalTheory_ThK_UnipDom_MatEq_fA_mulVec_left
-- name    : GlobalTheory.ThK.UnipDom.MatEq.fA_mulVec_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:26:14.664156+00:00
-- url     : https://prove2.me/theorems/734e1646-c2d3-5d1d-9675-c7fcbe791648
-- title:
--   Mat Eq: f A mul Vec left
-- statement:
--   The Mat Eq construction uses the f A mul Vec left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHyperbolicPlaneRestrictedForm.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHyperbolicPlaneRestrictedForm.lean#L46-L54

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_3a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHyperbolicPlaneRestrictedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.MatEq
open GlobalTheory.ThK.UnipDom.Additive
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.UnipDom.MatEq.fA_mulVec_left (σ : E →ₐ[F] E) {m n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (N : Matrix (Fin n) (Fin m) (AE F E)) (z : Fin m → AE F E) (w : Fin n → AE F E) :
    fA σ J (N *ᵥ z) w = z ⬝ᵥ fun j => fA σ J (N *ᵥ Pi.single j 1) w := by sorry
