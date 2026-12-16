-- Prove2me | Theorems.hex_85.hex_28.Thm_GlobalTheory_T_reprModTrivialQuotient_free_rank_twice_dimension
-- name    : GlobalTheory.T.reprModTrivialQuotient_free_rank_twice_dimension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:26:34.020879+00:00
-- url     : https://prove2.me/theorems/8528866c-3498-58a2-afb0-8ed98a8fb7f5
-- title:
--   T: repr Mod Trivial Quotient free rank twice dimension
-- statement:
--   The T construction uses the repr Mod Trivial Quotient free rank twice dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientFreeRankTwiceDimensionStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientFreeRankTwiceDimensionStatement.lean#L12-L13

import Mathlib
import Definitions.hex_1c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprModTrivialQuotientFreeRankTwiceDimension
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WpQTrivRight
import Definitions.hex_6c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprModTrivialQuotientFreeRankTwiceDimensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reprModTrivialQuotient_free_rank_twice_dimension : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (D : DegData R (maximalIdeal R)) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (N : GlobalTheory.Ex.NumD F) (ν : GlobalTheory.Ex.NumOf D.toPre F N) (n : ℕ), 0 < n → Nonempty (Additive (GlobalTheory.SympQ.Qq N n) ≃+ (Fin (2 * (D.toPre.P.g + Module.finrank ℤ D.toPre.X)) → ZMod n)) := by sorry
