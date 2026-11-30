-- Prove2me | Theorems.hex_83.hex_b8.Thm_GlobalTheory_exists_isCompact_open_preimage_eq_baseChange_atPrime
-- name    : GlobalTheory.exists_isCompact_open_preimage_eq_baseChange_atPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:49.201267+00:00
-- url     : https://prove2.me/theorems/83b888cf-453d-5aac-93af-cdb2b1191829
-- title:
--   Global Theory: exists is Compact open preimage eq base Change at Prime
-- statement:
--   The Global Theory construction uses the exists is Compact open preimage eq base Change at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenDescendsLocalizationPullback.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenDescendsLocalizationPullback.lean#L17-L25

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_90.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenDescendsLocalizationPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.exists_isCompact_open_preimage_eq_baseChange_atPrime : ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (T : Scheme.{0}) (π : T ⟶ Sp R) (U' : (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))).Opens), IsCompact (U' : Set (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) : Scheme.{0})) → ∃ U₀ : T.Opens, IsCompact (U₀ : Set T) ∧ pullback.fst π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) ⁻¹ᵁ U₀ = U' := by sorry
