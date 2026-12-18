-- Prove2me | Theorems.hex_92.hex_9b.Thm_UpperTheory_Gal_W2_rdForm_of
-- name    : UpperTheory.Gal.W2.rdForm_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:04:44.577327+00:00
-- url     : https://prove2.me/theorems/929bfa41-68d1-54ee-a577-0bc660be3a2c
-- title:
--   W2: rd Form of
-- statement:
--   The W2 construction uses the rd Form of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PRdForm.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PRdForm.lean#L22-L45

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_d7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionDivisorEq
import Definitions.hex_6a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorActionFormEqSimilitudeMul
import Definitions.hex_12.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PRdForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2

theorem UpperTheory.Gal.W2.rdForm_of :
    UpperTheory.Gal.W2.RdForm := by sorry
