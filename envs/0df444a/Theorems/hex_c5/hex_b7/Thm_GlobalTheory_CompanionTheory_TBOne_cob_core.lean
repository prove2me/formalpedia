-- Prove2me | Theorems.hex_c5.hex_b7.Thm_GlobalTheory_CompanionTheory_TBOne_cob_core
-- name    : GlobalTheory.CompanionTheory.TBOne.cob_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:35.424487+00:00
-- url     : https://prove2.me/theorems/c5b7fa7f-b691-5ada-8afa-944d038d0aab
-- title:
--   TBOne: cob core
-- statement:
--   The TBOne construction uses the cob core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SesLatticeTrivialQuotient.lean#L26-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SesLatticeTrivialQuotient.lean#L26-L107

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TBOne
open TensorProduct Module GlobalTheory.InvariantLift
variable {R F T V B M : Type} [CommRing R] [Field F] [Algebra R F] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module F V] [AddCommGroup B] [Module F B] [AddCommGroup M] [Module R M]

theorem GlobalTheory.CompanionTheory.TBOne.cob_core {ι : Type} [Fintype ι] (bT : Basis ι R T) (bV : Basis ι F V)
    (i : T →+ V) (hi : ∀ (c : R) t, i (c • t) = algebraMap R F c • i t) (β : M →+ B)
    (hβ : ∀ (c : R) m, β (c • m) = algebraMap R F c • β m) (hb : ∀ k, i (bT k) = bV k)
    (r : R) (Sa Sb : Submodule F B) (Nb : Submodule R M)
    (hbb : ∀ m, β m ∈ Sb ↔ m ∈ Nb)
    (hden : ∀ x ∈ Sa, ∃ (k : ℕ) (m : M), algebraMap R F r ^ k • x - β m ∈ Sb)
    {G : Type} (ρT : G → T →ₗ[R] T) (ρM : G → M →ₗ[R] M) (ρV : G → V →ₗ[F] V) (ρB : G → B →ₗ[F] B)
    (hiρ : ∀ g t, i (ρT g t) = ρV g (i t)) (hβρ : ∀ g m, β (ρM g m) = ρB g (β m))
    (hSb : ∀ g, ∀ x ∈ Sb, ρB g x ∈ Sb)
    (qb : G → (M ⧸ Nb) →ₗ[R] (M ⧸ Nb))
    (hqb : ∀ g m, qb g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρM g m))
    (y : V ⊗[F] B) (hy : y ∈ LinearMap.range (LinearMap.lTensor V Sa.subtype))
    (c : G → T) (one : M)
    (hc : ∀ g, TensorProduct.map (ρV g) (ρB g) y - y = i (c g) ⊗ₜ[F] β one) :
    ∃ (k : ℕ) (x : T ⊗[R] (M ⧸ Nb)), ∀ g,
      r ^ k • (c g ⊗ₜ[R] (Submodule.Quotient.mk one : M ⧸ Nb)) =
        TensorProduct.map (ρT g) (qb g) x - x := by sorry
