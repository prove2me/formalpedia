-- Prove2me | Theorems.hex_5b.hex_56.Thm_UpperTheory_Gal_W2_rPer_of
-- name    : UpperTheory.Gal.W2.rPer_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:20:04.831601+00:00
-- url     : https://prove2.me/theorems/5b5635c6-8b59-5005-9e1c-cb3de1d86e81
-- title:
--   W2: r Per of
-- statement:
--   The W2 construction uses the r Per of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/TTSymmApply.lean#L314-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/TTSymmApply.lean#L314-L399

import Definitions.hex_32.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LineBasis
import Definitions.hex_18.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_TTSymmApply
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

theorem UpperTheory.Gal.W2.rPer_of :
    UpperTheory.Gal.W2.SigB → UpperTheory.Gal.W2.LineBasis → UpperTheory.Gal.W2.TypeIso → UpperTheory.Gal.W2.HermOfJ → UpperTheory.Gal.W2.PlaceT → UpperTheory.Gal.W2.RPer := by sorry
