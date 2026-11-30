-- Prove2me | Theorems.hex_90.hex_32.Thm_GlobalTheory_PrimeToInertia_vanishing
-- name    : GlobalTheory.PrimeToInertia.vanishing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:24:13.953008+00:00
-- url     : https://prove2.me/theorems/90326804-f728-5a63-8a39-f1bd4ef70aca
-- title:
--   Prime To Inertia: vanishing
-- statement:
--   The Prime To Inertia construction uses the vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L314-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L314-L360

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
open IsLocalRing

theorem GlobalTheory.PrimeToInertia.vanishing {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} (hA : IsPlaceOver A v)
    {l : ℕ} (hl : l.Prime) (hv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal)
    {O Λ B : Type} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ] [Algebra O Λ]
    [IsLocalHom (algebraMap O Λ)] [AddCommGroup B] [Module Λ B] {r : ℕ}
    [TopologicalSpace O] [IsTopologicalRing O] [TopologicalSpace B] [DiscreteTopology B]
    (hO : IsAdic (maximalIdeal O)) (hlO : (l : O) ∈ maximalIdeal O)
    (ρ : G E Ω →* GL (Fin r) O) (hρ : Continuous fun g => ((ρ g : GL (Fin r) O) : Matrix (Fin r) (Fin r) O))
    (κ : G E Ω →* Λˣ) (hκ : IsOpen (κ.ker : Set (G E Ω))) (hκl : ∀ g, ∃ n, κ g ^ (l ^ n) = 1)
    (hB : ∀ b : B, ∃ n, ∀ x ∈ maximalIdeal Λ ^ n, x • b = 0)
    {σ : G E Ω} (hσ : σ ∈ Ine (F := E) A)
    (hu : IsUnit (((ρ σ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) - 1).det) :
    H0 ((repOn ρ κ B).comp (Dec (F := E) A).subtype) = ⊥ ∧
      Subsingleton (H1 ((repOn ρ κ B).comp (Dec (F := E) A).subtype)) ∧
      Subsingleton (H2 ((repOn ρ κ B).comp (Dec (F := E) A).subtype)) := by sorry
