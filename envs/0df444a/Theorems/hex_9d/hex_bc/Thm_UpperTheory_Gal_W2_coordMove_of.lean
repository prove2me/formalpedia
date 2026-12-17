-- Prove2me | Theorems.hex_9d.hex_bc.Thm_UpperTheory_Gal_W2_coordMove_of
-- name    : UpperTheory.Gal.W2.coordMove_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:04.342993+00:00
-- url     : https://prove2.me/theorems/9dbc3cf9-848b-5a67-b6ae-17fe3c9bdc59
-- title:
--   W2: coord Move of
-- statement:
--   The W2 construction uses the coord Move of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PCoordMove.lean#L21-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PCoordMove.lean#L21-L65

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_ef.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PCoordMove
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

theorem UpperTheory.Gal.W2.coordMove_of :
    UpperTheory.Gal.W2.CoordMove := by sorry
