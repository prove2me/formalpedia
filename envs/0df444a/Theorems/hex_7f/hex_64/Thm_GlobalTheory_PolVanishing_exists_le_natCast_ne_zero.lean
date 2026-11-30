-- Prove2me | Theorems.hex_7f.hex_64.Thm_GlobalTheory_PolVanishing_exists_le_natCast_ne_zero
-- name    : GlobalTheory.PolVanishing.exists_le_natCast_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:06:48.575808+00:00
-- url     : https://prove2.me/theorems/7f645842-870c-5962-a936-fcd28b9a7a91
-- title:
--   Pol Vanishing: exists le nat Cast ne zero
-- statement:
--   The Pol Vanishing construction uses the exists le nat Cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsLeNatCastNeZero.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsLeNatCastNeZero.lean#L97-L100

import Mathlib
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SerreVanishingCubeTotalComplexExactAtStatement
import Definitions.hex_98.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExactAtSectionCubeOfMulPullbackStatement
import Definitions.hex_50.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyEquivOfAffineCovers
import Definitions.hex_0a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SecCubeExactAtZeroAndOne
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory
open GlobalTheory GlobalTheory.PolVanishing
variable {X : Scheme.{0}} {L : LB X}
variable {R : Type} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}

theorem GlobalTheory.PolVanishing.exists_le_natCast_ne_zero (K : Type) [Field K] (B : ℕ) : ∃ m : ℕ, B ≤ m ∧ (m : K) ≠ 0 := by sorry
