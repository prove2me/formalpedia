-- Prove2me | Theorems.hex_b6.hex_2e.Thm_GlobalTheory_T_exists_lieBasis_away_avoiding_two_primes
-- name    : GlobalTheory.T.exists_lieBasis_away_avoiding_two_primes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:35:52.58946+00:00
-- url     : https://prove2.me/theorems/b62ebe14-d62f-4f71-934c-664b24a0bbc9
-- title:
--   T: exists lie Basis away avoiding two primes
-- statement:
--   The T construction uses the exists lie Basis away avoiding two primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/LieFreeNearTwoPrimesStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/LieFreeNearTwoPrimesStatement.lean#L13-L14

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieFreeNearTwoPrimes
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_49.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieFreeNearTwoPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lieBasis_away_avoiding_two_primes : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (n : ℕ), SmoothOfRelativeDimension n G.hom → ∀ p q : PrimeSpectrum R, ∃ r : R, r ∉ p.asIdeal ∧ r ∉ q.asIdeal ∧ ∃ v : Fin n → (epsR (Localization.Away r) ⟶ (Over.pullback (spMap (algebraMap R (Localization.Away r)))).obj G), IsLieBasis v := by sorry
