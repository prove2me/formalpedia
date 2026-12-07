-- Prove2me | Theorems.hex_c5.hex_c5.Thm_GlobalTheory_PlaneLeviHermAt_frame_inv
-- name    : GlobalTheory.PlaneLeviHermAt.frame_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:31.35132+00:00
-- url     : https://prove2.me/theorems/c5c562d8-9895-5abe-ada7-5ec3980f2829
-- title:
--   Plane Levi Herm At: frame inv
-- statement:
--   The Plane Levi Herm At construction uses the frame inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementLocalIdeleExists.lean#L37-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementLocalIdeleExists.lean#L37-L68

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_61.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementLocalIdeleExists
import Theorems.hex_e8.hex_54.Thm_GlobalTheory_AdelicLatMove_frame_inv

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviHermAt
open GlobalTheory.LeviElem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PlaneLeviHermAt.frame_inv (σ : E →ₐ[F] E) (B : Base F E) {b a' : ℕ} (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (hB : B.IsGood σ) (hG : G.IsGood B) (hG₁ : G₁.IsGood B)
    (hH : H.IsAdapted σ B G.V G₁.V 0 (b + 1)) :
    ∃ Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) (AE F E),
      (Matrix.fromCols (incM F H.ι) (cols2 (incV F H.x) (incV F H.y)) : Matrix (Fin (b + 2)) (Fin b ⊕ Fin 2) (AE F E)) * Q = 1 := by sorry
