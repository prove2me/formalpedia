-- Prove2me | Theorems.hex_4b.hex_13.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_exists_wild_conj
-- name    : GlobalTheory.Proof.EigenvalueCoprimeConjugation.exists_wild_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:47:48.427482+00:00
-- url     : https://prove2.me/theorems/4b134fc2-9a3a-539a-8dae-f7112ee5d366
-- title:
--   Eigenvalue Coprime Conjugation: exists wild conj
-- statement:
--   The Eigenvalue Coprime Conjugation construction uses the exists wild conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L58-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L58-L92

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EigenvalueCoprimeConjugation
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual Formalism.CyclotomicNorms ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.WeilDeligne GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes

theorem GlobalTheory.Proof.EigenvalueCoprimeConjugation.exists_wild_conj {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (hA : IsPlaceOver A w) {Γ : Type} [Group Γ]
    (ρ : G E Ω →* Γ) (ho : IsOpen (ρ.ker : Set (G E Ω))) {t φ : G E Ω} {q : ℕ} (ht : t ∈ Ine (F := E) A)
    (hφ : IsFrob A q φ) {n : ℕ} (hn : (n : 𝓞 E) ∉ w.asIdeal) (hord : ρ t ^ n = 1) :
    ∃ u ∈ Wild E A, ρ ((u * φ) * t * (u * φ)⁻¹) = ρ t ^ q := by sorry
