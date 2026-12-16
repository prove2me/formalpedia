-- Prove2me | Theorems.hex_cf.hex_8d.Thm_GlobalTheory_ThKIsoMove_isolate
-- name    : GlobalTheory.ThKIsoMove.isolate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:14:49.131484+00:00
-- url     : https://prove2.me/theorems/cf8dee80-eb89-588b-81c7-95411c259dc6
-- title:
--   Th KIso Move: isolate
-- statement:
--   The Th KIso Move construction uses the isolate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationEquivariant.lean#L72-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationEquivariant.lean#L72-L95

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionRankStatement
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumInvariantRationalUnitaryStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ca.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairingRankOneStatement
import Definitions.hex_8e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormSurjectiveAdelicStatement
import Definitions.hex_b7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishingStatement
import Definitions.hex_99.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationEquivariant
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKIsoMove
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKIsoMove.isolate {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E}
    {om : Rep σ X W} {r s r' s' : ℕ} (hP : IsPair B M χX χW om r s r' s') {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
    {i₀ i₁ : ℕ} (hH : H'.IsAdapted σ B W W₁ i₀ i₁) (D : Fn F n d → ℂ)
    (hD : ∀ c : ℂ, ∀ Ψ ∈ schA F (Fin n × Fin d), D (c • Ψ) = c * D Ψ)
    (hinv : ∀ y : Fin n → AE F E, ∀ Ψ ∈ schA F (Fin n × Fin d), D (M.co.rho B.ψ (Matrix.vecMulVec y (incV F H'.x)) Ψ) = D Ψ)
    (hsum : ∀ Ψ ∈ schA F (Fin n × Fin d), Summable (fun ξ : Fin n → E => D (M.co.rho B.ψ (Matrix.vecMulVec (incV F ξ) (incV F H'.y)) Ψ)) ∧
      ∑' ξ : Fin n → E, D (M.co.rho B.ψ (Matrix.vecMulVec (incV F ξ) (incV F H'.y)) Ψ) = 0) :
    ∀ Ψ ∈ schA F (Fin n × Fin d), D Ψ = 0 := by sorry
