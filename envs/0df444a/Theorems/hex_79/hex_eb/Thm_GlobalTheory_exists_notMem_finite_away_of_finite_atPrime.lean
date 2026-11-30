-- Prove2me | Theorems.hex_79.hex_eb.Thm_GlobalTheory_exists_notMem_finite_away_of_finite_atPrime
-- name    : GlobalTheory.exists_notMem_finite_away_of_finite_atPrime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:31:51.912212+00:00
-- url     : https://prove2.me/theorems/79eb1c59-cbd1-5b61-8044-e394f7307760
-- title:
--   Global Theory: exists not Mem finite away of finite at Prime
-- statement:
--   The Global Theory construction uses the exists not Mem finite away of finite at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSpreadsOutFromLocalizationAtPrime.lean#L25-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSpreadsOutFromLocalizationAtPrime.lean#L25-L71

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpreadsOutFromLocalizationAtPrime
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

theorem GlobalTheory.exists_notMem_finite_away_of_finite_atPrime :
    ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (B : Type) [CommRing B] [Algebra R B] [Algebra.FiniteType R B], Module.Finite (Localization.AtPrime q.asIdeal) ((Localization.AtPrime q.asIdeal) ⊗[R] B) → ∃ r : R, r ∉ q.asIdeal ∧ Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] B) := by sorry
