-- Prove2me | Theorems.hex_ae.hex_03.Thm_GlobalTheory_InvariantLift_core
-- name    : GlobalTheory.InvariantLift.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:53:56.209053+00:00
-- url     : https://prove2.me/theorems/ae033bbb-c22f-56c3-88df-decf59cf8ab6
-- title:
--   Invariant Lift: core
-- statement:
--   The Invariant Lift construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L85-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L85-L177

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
variable {R F T V B M : Type} [CommRing R] [Field F] [Algebra R F] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module F V] [AddCommGroup B] [Module F B] [AddCommGroup M] [Module R M]

theorem GlobalTheory.InvariantLift.core {ι : Type} [Fintype ι] (bT : Basis ι R T) (bV : Basis ι F V)
    (i : T →+ V) (hi : ∀ (c : R) t, i (c • t) = algebraMap R F c • i t) (β : M →+ B)
    (hβ : ∀ (c : R) m, β (c • m) = algebraMap R F c • β m) (hb : ∀ k, i (bT k) = bV k)
    (r : R) (Sa Se Sb : Submodule F B) (Ne Nb : Submodule R M) (hbe : Sb ≤ Se)
    (ha : ∀ m, β m ∈ Sa) (he : ∀ m, β m ∈ Se ↔ m ∈ Ne) (hbb : ∀ m, β m ∈ Sb ↔ m ∈ Nb)
    (hden : ∀ x ∈ Sa, ∃ (k : ℕ) (m : M), algebraMap R F r ^ k • x - β m ∈ Sb)
    {G : Type} (ρT : G → T →ₗ[R] T) (ρM : G → M →ₗ[R] M) (ρV : G → V →ₗ[F] V) (ρB : G → B →ₗ[F] B)
    (hiρ : ∀ g t, i (ρT g t) = ρV g (i t)) (hβρ : ∀ g m, β (ρM g m) = ρB g (β m))
    (hSb : ∀ g, ∀ x ∈ Sb, ρB g x ∈ Sb)
    (qe : G → (M ⧸ Ne) →ₗ[R] (M ⧸ Ne)) (hqe : ∀ g m, qe g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρM g m))
    (qb : G → (M ⧸ Nb) →ₗ[R] (M ⧸ Nb)) (hqb : ∀ g m, qb g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρM g m))
    (ht : ∀ y ∈ LinearMap.range (LinearMap.lTensor V Sa.subtype),
      (∀ g, TensorProduct.map (ρV g) (ρB g) y - y ∈ LinearMap.range (LinearMap.lTensor V Se.subtype)) →
      ∃ w, (∀ g, TensorProduct.map (ρV g) (ρB g) w = w) ∧
        w ∈ LinearMap.range (LinearMap.lTensor V Sa.subtype) ∧
        y - w ∈ LinearMap.range (LinearMap.lTensor V Se.subtype))
    (p : (M ⧸ Nb) →ₗ[R] (M ⧸ Ne)) (hp : ∀ m, p (Submodule.Quotient.mk m) = Submodule.Quotient.mk m)
    (z : T ⊗[R] (M ⧸ Ne)) (hz : ∀ g, TensorProduct.map (ρT g) (qe g) z = z) :
    ∃ (k : ℕ) (x : T ⊗[R] (M ⧸ Nb)), (∀ g, TensorProduct.map (ρT g) (qb g) x = x) ∧
      LinearMap.lTensor T p x = r ^ k • z := by sorry
