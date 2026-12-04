-- Prove2me | Theorems.hex_7c.hex_fe.Thm_UpperTheory_Gal_W2_rootSumWOff_of
-- name    : UpperTheory.Gal.W2.rootSumWOff_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:10.593482+00:00
-- url     : https://prove2.me/theorems/7cfe6219-564f-53e6-b430-f271089c04a4
-- title:
--   W2: root Sum WOff of
-- statement:
--   The W2 construction uses the root Sum WOff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PRootSumWOff.lean#L111-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PRootSumWOff.lean#L111-L192

import Definitions.hex_28.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_RootSumWOff
import Definitions.hex_86.hex_62.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOffClrHolds
import Definitions.hex_30.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PRootSumWOff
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
open scoped Classical

theorem UpperTheory.Gal.W2.rootSumWOff_of :
    UpperTheory.Gal.W2.RootSumWOff := by sorry
