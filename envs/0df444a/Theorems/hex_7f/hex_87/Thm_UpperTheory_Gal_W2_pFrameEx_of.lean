-- Prove2me | Theorems.hex_7f.hex_87.Thm_UpperTheory_Gal_W2_pFrameEx_of
-- name    : UpperTheory.Gal.W2.pFrameEx_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:08.018105+00:00
-- url     : https://prove2.me/theorems/7f87bfa0-c026-544d-a519-effb49ae5ffa
-- title:
--   W2: p Frame Ex of
-- statement:
--   The W2 construction uses the p Frame Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPFrameEx.lean#L51-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPFrameEx.lean#L51-L208

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Definitions.hex_39.hex_ee.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsGlobalApproxOfLocalModPPowConj
import Definitions.hex_26.hex_63.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsBoundedDenominatorOfLocalIntegralityConj
import Definitions.hex_83.hex_ba.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsFinsetSpanOfIntegralMultiples
import Definitions.hex_68.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPFrameEx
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
open UpperTheory.Gal.W2.HermitianFrame

theorem UpperTheory.Gal.W2.pFrameEx_of :
    UpperTheory.Gal.W2.FMat → UpperTheory.Gal.W2.FForm → UpperTheory.Gal.W2.SN → UpperTheory.Gal.W2.FTrace → UpperTheory.Gal.W2.FInt → UpperTheory.Gal.W2.FApprox → UpperTheory.Gal.W2.PFrameEx := by sorry
