-- Prove2me | Theorems.hex_94.hex_3e.Thm_UpperTheory_Gal_W2_fixedPoints_integral_base_of_uniformisation
-- name    : UpperTheory.Gal.W2.fixedPoints_integral_base_of_uniformisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:23.599848+00:00
-- url     : https://prove2.me/theorems/943e3044-f2f5-5fc1-b73e-df74cd97442b
-- title:
--   W2: fixed Points integral base of uniformisation
-- statement:
--   The W2 construction uses the fixed Points integral base of uniformisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/FixedPointsIntegralBaseOfUniformisation.lean#L70-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/FixedPointsIntegralBaseOfUniformisation.lean#L70-L190

import Definitions.hex_ac.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_HeckeFixedPointCMCycleClass
import Definitions.hex_6e.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_FixedPointsIntegralBaseOfUniformisation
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

theorem UpperTheory.Gal.W2.fixedPoints_integral_base_of_uniformisation :
    UpperTheory.Gal.W2.RhoSig → UpperTheory.Gal.W2.GUnif → UpperTheory.Gal.W2.PDicEx → UpperTheory.Gal.W2.RDicEx → UpperTheory.Gal.W2.UnifG → UpperTheory.Gal.W2.StabTriv → UpperTheory.Gal.W2.FixFwd → UpperTheory.Gal.W2.FixEq → UpperTheory.Gal.W2.FixGa → UpperTheory.Gal.W2.FixLoc → UpperTheory.Gal.W2.TanExists → UpperTheory.Gal.W2.FixFinite → UpperTheory.Gal.W2.PowSm → UpperTheory.Gal.W2.PwOver → UpperTheory.Gal.W2.SumPts → UpperTheory.Gal.W2.EigSame → UpperTheory.Gal.W2.HeckeFixedPointCMCycleClass := by sorry
