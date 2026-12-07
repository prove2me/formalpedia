-- Prove2me | Theorems.hex_b8.hex_00.Thm_GlobalTheory_PlaneBasisInv_det_ne
-- name    : GlobalTheory.PlaneBasisInv.det_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:07:21.774029+00:00
-- url     : https://prove2.me/theorems/b8006dd1-eab3-5b9c-8536-5a1518ce6720
-- title:
--   Plane Basis Inv: det ne
-- statement:
--   The Plane Basis Inv construction uses the det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleHypothesisForm.lean#L72-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleHypothesisForm.lean#L72-L101

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleHypothesisForm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.PlaneBasisInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PlaneBasisInv.det_ne {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) (B : Base F E) {n n₁ : ℕ} (H : Plane E n n₁)
    (Y : Spc F E n) (Y₁ : Spc F E n₁) (i₀ i₁ : ℕ) (h : H.IsAdapted σ B Y Y₁ i₀ i₁) (ε : E)
    (hJ : ∀ i j, σ (Y.J j i) = ε * Y.J i j) (h₁ : Y₁.J.det ≠ 0) (M : Matrix (Fin n) (Fin n) E)
    (k₀ k₁ : Fin n) (g : Fin n₁ → Fin n) (hg : Function.Injective g) (h01 : k₀ ≠ k₁)
    (hg0 : ∀ j, g j ≠ k₀) (hg1 : ∀ j, g j ≠ k₁) (hall : ∀ i, i = k₀ ∨ i = k₁ ∨ ∃ j, g j = i)
    (hx : ∀ r, M r k₀ = H.x r) (hy : ∀ r, M r k₁ = H.y r) (hι : ∀ r j, M r (g j) = H.ι r j) : M.det ≠ 0 := by sorry
