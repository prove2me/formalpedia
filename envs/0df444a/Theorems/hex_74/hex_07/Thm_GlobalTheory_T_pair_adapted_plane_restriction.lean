-- Prove2me | Theorems.hex_74.hex_07.Thm_GlobalTheory_T_pair_adapted_plane_restriction
-- name    : GlobalTheory.T.pair_adapted_plane_restriction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:02:40.302238+00:00
-- url     : https://prove2.me/theorems/74074bb6-0867-52bb-86b9-7ad0467b60c1
-- title:
--   T: pair adapted plane restriction
-- statement:
--   The T construction uses the pair adapted plane restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneRestrictionStatement.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneRestrictionStatement.lean#L16-L30

import Mathlib
import Definitions.hex_8c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneRestriction
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_4a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneRestrictionStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pair_adapted_plane_restriction : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ →
      ∀ (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁), IsEv B M M₁ 1 H'.ι (iso0 n H') e₀ →
      ∃ (Y₀ : Submodule F (Fin n × Fin d → F)) (S : Fn F n d → Fn F n d),
        (∀ φ ∈ schA F (Fin n × Fin d), S φ ∈ schA F (Fin n × Fin d)) ∧
        (∀ Φ ∈ schA F (Fin n × Fin d), ∃ φ ∈ schA F (Fin n × Fin d), S φ = Φ) ∧
        (∀ l ∈ (adeleClass F).adm (Fin n × Fin d), ∃ l' ∈ (adeleClass F).adm (Fin n × Fin d),
          ∀ φ ∈ schA F (Fin n × Fin d), l' φ = l (S φ)) ∧
        (∀ (t : AF F), ∀ y ∈ Y₀, ∃ u ∈ (iso0 n H' : Set (Matrix (Fin n) (Fin d) (AE F E))),
          ∀ φ ∈ schA F (Fin n × Fin d), S (schr B.ψ (0, t • fun i => algebraMap F (AF F) (y i)) φ) = M.co.rho B.ψ u (S φ)) ∧
        (∀ φ ∈ schA F (Fin n × Fin d), e₀ (S φ) = 0 →
          ∀ x : Fin n × Fin d → AF F, (∀ y ∈ Y₀, x ⬝ᵥ (fun i => algebraMap F (AF F) (y i)) = 0) → φ x = 0) := by sorry
