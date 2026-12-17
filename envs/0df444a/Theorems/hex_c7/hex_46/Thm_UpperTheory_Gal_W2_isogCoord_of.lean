-- Prove2me | Theorems.hex_c7.hex_46.Thm_UpperTheory_Gal_W2_isogCoord_of
-- name    : UpperTheory.Gal.W2.isogCoord_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:28:38.236323+00:00
-- url     : https://prove2.me/theorems/c7465a7a-a693-52f9-b48a-25cffef6d021
-- title:
--   W2: isog Coord of
-- statement:
--   The W2 construction uses the isog Coord of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PIsogCoord.lean#L100-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PIsogCoord.lean#L100-L200

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_52.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFiberMeasuresChangeOfForm
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Definitions.hex_39.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPosDenominatorOfIsCompactFiniteAdeleStatement
import Definitions.hex_62.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PIsogCoord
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
open UpperTheory.Gal.W2.IsogenyReduction

theorem UpperTheory.Gal.W2.isogCoord_of :
    UpperTheory.Gal.W2.AdOfWit → UpperTheory.Gal.W2.CoordKN → UpperTheory.Gal.W2.IsogForm → UpperTheory.Gal.W2.RdDense → UpperTheory.Gal.W2.IsogCoord := by sorry
