-- Prove2me | Theorems.hex_61.hex_b6.Thm_UpperTheory_Gal_W2_fInt_of
-- name    : UpperTheory.Gal.W2.fInt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:18:48.750965+00:00
-- url     : https://prove2.me/theorems/61b6d8ed-1bcb-5fa8-8dac-92505c4f05cd
-- title:
--   W2: f Int of
-- statement:
--   The W2 construction uses the f Int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/IntegralMultipleCoprime.lean#L118-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/IntegralMultipleCoprime.lean#L118-L131

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Definitions.hex_e0.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_IntegralMultipleCoprime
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

theorem UpperTheory.Gal.W2.fInt_of :
    UpperTheory.Gal.W2.EmbAll → UpperTheory.Gal.W2.FInt := by sorry
