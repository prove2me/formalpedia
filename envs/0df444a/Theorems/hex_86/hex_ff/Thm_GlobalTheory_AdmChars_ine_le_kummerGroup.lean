-- Prove2me | Theorems.hex_86.hex_ff.Thm_GlobalTheory_AdmChars_ine_le_kummerGroup
-- name    : GlobalTheory.AdmChars.ine_le_kummerGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:43:17.389043+00:00
-- url     : https://prove2.me/theorems/86ff8709-c0a5-5672-a118-31306af07bb2
-- title:
--   Adm Chars: ine le kummer Group
-- statement:
--   The Adm Chars construction uses the ine le kummer Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotValuationNatCastLtOne.lean#L171-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotValuationNatCastLtOne.lean#L171-L183

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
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

theorem GlobalTheory.AdmChars.ine_le_kummerGroup {N : ℕ} {U : Set Eˣ} {v : HeightOneSpectrum (𝓞 E)} (hN : (N : 𝓞 E) ∉ v.asIdeal)
    (hU : ∀ u ∈ U, v.valuation E (u : E) = 1) {A : ValuationSubring Ω} (hA : IsPlaceOver A v) :
    Ine (F := E) A ≤ kummerGroup Ω N U := by sorry
