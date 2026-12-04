-- Prove2me | Theorems.hex_9d.hex_34.Thm_GlobalTheory_NewPrime_det_ne_zero
-- name    : GlobalTheory.NewPrime.det_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:04.362591+00:00
-- url     : https://prove2.me/theorems/9d34c8a1-6af5-587f-993e-5386b8f22ac1
-- title:
--   New Prime: det ne zero
-- statement:
--   The New Prime construction uses the det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AntiOfKer.lean#L85-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AntiOfKer.lean#L85-L151

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_0b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCConj
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_f5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentationStatement
import Definitions.hex_25.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalSelmerCocycleMapAlgHomStatement
import Definitions.hex_db.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonCocyclesStatement
import Definitions.hex_9c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerUnramifiedOfVanishInertiaGeneratorsStatement
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroupStatement
import Definitions.hex_8a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentationStatement
import Definitions.hex_46.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalCocycleRowsRelationNewPlaceStatement
import Definitions.hex_63.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityRelaxedSelmerDualSelmerNewPlaceStatement
import Definitions.hex_4d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNewPlaceFrobeniusConjugateModOpenNormalSubStatement
import Definitions.hex_0e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLambdaAlgebraHomEvaluationStatement
import Definitions.hex_65.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfLowCoeffOfNilpotentMultipleStatement
import Definitions.hex_71.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPowStatement
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetupOfFactorStatement
import Definitions.hex_cd.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniversalSelmerCocycleBaseChangeStatement
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerfectPairingFiniteModuleRowsCriterionStatement
import Definitions.hex_7e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvDualOfSetupStatement
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDualSelmerClassNotKilledStatement
import Definitions.hex_49.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerOrderFormulaDualSelmerStatement
import Definitions.hex_83.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalInvariantsKilledStatement
import Definitions.hex_6e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmallSubgroupCocycleFormNeZeroStatement
import Definitions.hex_ef.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupTwoCocyclesStatement
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaVanishingNoInvariantsFirstHalfPlacesStatement
import Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingSqZeroNilpotentAugmentedStatement
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroLowCoeffThreeNilpotentsStatement
import Definitions.hex_b1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntiOfKer
import Theorems.hex_59.hex_b4.Thm_GlobalTheory_LowDet_det_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
noncomputable section
open GlobalTheory GlobalTheory.NewPrime
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw} {s : X.Sig i}

theorem GlobalTheory.NewPrime.det_ne_zero (hPT : PoitouTateTotallyComplex) (hT : TameLocal) (hl : 0 < nu X i) {M : ℕ} {L : Subgroup (GE N)} {z : GE N}
    {p : PlE D.host} {d : GE N →* Multiplicative (ZMod (X.l i ^ M))} {σ γ : GE N} (h3 : nu X i + 2 ≤ M) (hL : Small2 i s M L z)
    (hp : NewPl i M L p d σ γ) {A : Type} [CommRing A] [IsLocalRing A] [Finite A] [Algebra (X.O0 i) A]
    [TopologicalSpace A] [DiscreteTopology A] {κ : GE N →* Aˣ} {Q Q' : Finset (PlE D.host)}
    {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)} (hS : Setup bkP i s κ Q) (hK : Kills i A) (hρ : IsDual i s ρ)
    (ha : AntiHom X.cc κ) (hκ : ∀ g ∈ DecV N p, κ g = 1) (hQ : ∀ v, v ∈ Q' ↔ v ∈ Q ∨ Over p v)
    {Y : Type} [AddCommGroup Y] [Module A Y] [TopologicalSpace Y] [DiscreteTopology Y]
    {β : Y →+ A →+ ZMod (X.l i ^ (nu X i + 1))} (hβ : Perf A β)
    (hcog : ∀ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) A) (v : Fin a → A),
      (∀ x : Fin a → Y, matAct Φ x = 0 → ∑ j, v j • x j = 0) → v ∈ what₂ Φ)
    {a : ℕ} {Ψ : Matrix (Fin a) (Fin a) A} {Z : GE N → Matrix (Fin D.R.r) (Fin a) A} (hZ : Univ bkP i s κ Q Ψ Z)
    {y : Z1 (repOn ρ κ⁻¹ A)} (hy : DualSel bkP i s κ ρ β Q y) (l₀ : Fin a)
    (hB : bform (X := X) (fun g => rect (Z g) fun c => Ψ.adjugate c l₀) y.1 σ ≠ 0)
    {B : Type} [CommRing B] [Algebra (X.O0 i) B] (π : B →ₐ[X.O0 i] A) {x₁ x₂ : B} (hπ : Function.Surjective π)
    (hker : ∀ b, π b = 0 → b ∈ Ideal.span {x₁, x₂}) (h1 : π x₁ = 0) (h2 : π x₂ = 0) (h11 : x₁ * x₁ = 0)
    (h22 : x₂ ^ (2 * D.R.r) = 0) (h12 : ∀ f, x₁ * x₂ ^ (2 * D.R.r - 1) * f = 0 → π f = 0)
    {κ' : GE N →* Bˣ} (hκ' : ∀ g, ((κ g : Aˣ) : A) = π (κ' g : Bˣ)) (hK' : Kills i B) (ha' : AntiHom X.cc κ')
    (hI : ∀ τ ∈ Ine (F := D.host.E) (N.plOm.1 p), ((κ' τ : Bˣ) : B) * (1 + x₁) ^ (Multiplicative.toAdd (d τ)).val = 1)
    (hσ : ((κ' σ : Bˣ) : B) * (1 + x₂) = 1) {a' : ℕ} {Φ' : Matrix (Fin a') (Fin a') B}
    {Z' : GE N → Matrix (Fin D.R.r) (Fin a') B} (hZ' : Univ bkP i s κ' Q' Φ' Z') : Φ'.det ≠ 0 := by sorry
