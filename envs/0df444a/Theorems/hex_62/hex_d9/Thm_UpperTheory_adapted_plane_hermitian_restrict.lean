-- Prove2me | Theorems.hex_62.hex_d9.Thm_UpperTheory_adapted_plane_hermitian_restrict
-- name    : UpperTheory.adapted_plane_hermitian_restrict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:50:26.793068+00:00
-- url     : https://prove2.me/theorems/62d9cd13-1121-5c16-9f0f-4edd82e68d12
-- title:
--   Upper Theory: adapted plane hermitian restrict
-- statement:
--   The Upper Theory construction uses the adapted plane hermitian restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdaptedPlaneHermitianRestrict.lean#L177-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdaptedPlaneHermitianRestrict.lean#L177-L198

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_b8.hex_a1.Def_Development_AutomorphicArithmetic_DivisorFrames_AdaptedPlaneHermitianRestrict
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped Classical

theorem UpperTheory.adapted_plane_hermitian_restrict :
    GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d n₁ d₁ r s i₀ i₁ j₀ j₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁)
                 (M : Model σ X W) (M₁ : Model σ X₁ W₁) (H : Plane E n n₁) (H' : Plane E d d₁) (χX χW : Chr F E) (om : Rep σ X W),
                 B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B X X₁ i₀ i₁ → H'.IsAdapted σ B W W₁ j₀ j₁ → M.IsGood B.ψ → M₁.IsGood B.ψ →
                 M.IsWeil B.ψ χX χW om → ∀ e, IsEv B M M₁ H.ι H'.ι (isoB H H') e → ∀ ei ev, IsLocPart M M₁ e ei ev →
                 ∀ k ∈ UAt σ X (evI F), ∀ (u : Fin n → AE F E) (z : AE F E) (f : SInf F (Fin n × Fin d)),
                   ei (locOpInf (M.co.rho B.ψ (partInf F (cA σ z • Matrix.vecMulVec (incV F H.y) (incV F H'.x))))
                     (locOpInf (om (k, 1)) (locOpInf (M.co.rho B.ψ (partInf F (Matrix.vecMulVec u (incV F H'.x)))) f))) =
                   ei (locOpInf (M.co.rho B.ψ (partInf F (cA σ (z + (mat k⁻¹ *ᵥ incV F H.x) ⬝ᵥ (incM F X.J *ᵥ fun i => cA σ (u i))) •
                     Matrix.vecMulVec (incV F H.y) (incV F H'.x)))) (locOpInf (om (k, 1)) f)) := by sorry
