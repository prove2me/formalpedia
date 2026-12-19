-- Prove2me | Theorems.hex_be.hex_63.Thm_UpperTheory_Gal_W2_pkLat_of
-- name    : UpperTheory.Gal.W2.pkLat_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:59:03.967252+00:00
-- url     : https://prove2.me/theorems/be634b81-2c57-5469-95df-a8d282385d83
-- title:
--   W2: pk Lat of
-- statement:
--   The W2 construction uses the pk Lat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPkLat.lean#L214-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPkLat.lean#L214-L263

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Definitions.hex_05.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPkLat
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

theorem UpperTheory.Gal.W2.pkLat_of :
    UpperTheory.Gal.W2.OOnto → UpperTheory.Gal.W2.MemDual → UpperTheory.Gal.W2.PLatOf → UpperTheory.Gal.W2.PkLat := by sorry
