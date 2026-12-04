-- Prove2me | Theorems.hex_ae.hex_9c.Thm_UpperTheory_Gal_W2_powSumRat_of
-- name    : UpperTheory.Gal.W2.powSumRat_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:41:01.974672+00:00
-- url     : https://prove2.me/theorems/ae9ccffc-80dc-5d8c-9352-f090f77e8f74
-- title:
--   W2: pow Sum Rat of
-- statement:
--   The W2 construction uses the pow Sum Rat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPowSumRat.lean#L78-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPowSumRat.lean#L78-L97

import Definitions.hex_28.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_RootSumWOff
import Definitions.hex_24.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPowSumRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR Polynomial UpperTheory.Gal.W2

theorem UpperTheory.Gal.W2.powSumRat_of :
    UpperTheory.Gal.W2.TraceLat → UpperTheory.Gal.W2.TraceDual → UpperTheory.Gal.W2.PowSumRat := by sorry
