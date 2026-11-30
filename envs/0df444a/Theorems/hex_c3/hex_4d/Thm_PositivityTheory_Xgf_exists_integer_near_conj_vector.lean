-- Prove2me | Theorems.hex_c3.hex_4d.Thm_PositivityTheory_Xgf_exists_integer_near_conj_vector
-- name    : PositivityTheory.Xgf.exists_integer_near_conj_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:38:23.062025+00:00
-- url     : https://prove2.me/theorems/c34d916d-2bcd-5c6f-85f0-8d73cce1a06e
-- title:
--   Xgf: exists integer near conj vector
-- statement:
--   The Xgf construction uses the exists integer near conj vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsIntegerNearConjVector.lean#L10-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsIntegerNearConjVector.lean#L10-L75

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_7c.hex_e1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsIntegerNearConjVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf

theorem PositivityTheory.Xgf.exists_integer_near_conj_vector : ∀ (E : Type) [Field E] [NumberField E], ∃ B : ℝ, ∀ c : (E →+* ℂ) → ℂ, (∀ τ, c (ComplexEmbedding.conjugate τ) = starRingEnd ℂ (c τ)) → ∃ a : 𝓞 E, ∀ τ : E →+* ℂ, ‖τ (a : E) - c τ‖ ≤ B := by sorry
