-- Prove2me | Theorems.hex_8b.hex_c3.Thm_GlobalTheory_AdmChars_exists_residue_char
-- name    : GlobalTheory.AdmChars.exists_residue_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:11.320322+00:00
-- url     : https://prove2.me/theorems/8bc3e0cc-bd16-5c6b-8307-e8a21de7a13a
-- title:
--   Adm Chars: exists residue char
-- statement:
--   The Adm Chars construction uses the exists residue char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotValuationNatCastLtOne.lean#L219-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotValuationNatCastLtOne.lean#L219-L306

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem GlobalTheory.AdmChars.exists_residue_char [IsAlgClosure E Ω] {N : ℕ} {P : HeightOneSpectrum (𝓞 E)} (hN : (N : 𝓞 E) ∉ P.asIdeal)
    {A : ValuationSubring Ω} (hA : IsPlaceOver A P) {σ : G E Ω} (hF : IsFrob A (normV P) σ)
    (hσ : ∀ y : Ω, y ^ N = 1 → σ y = y) :
    ∃ ω : Eˣ →* Multiplicative (ZMod N),
      (∀ (α : Eˣ) (y : Ω), y ^ N = algebraMap E Ω (α : E) → σ y = y → ω α = 1) ∧
      (∀ (α : Eˣ) (x : 𝓞 E), (α : E) = x → x - 1 ∈ P.asIdeal → ω α = 1) ∧
      ∀ c, ∃ (α : Eˣ) (x : 𝓞 E), (α : E) = x ∧ x ∉ P.asIdeal ∧ ω α = c := by sorry
