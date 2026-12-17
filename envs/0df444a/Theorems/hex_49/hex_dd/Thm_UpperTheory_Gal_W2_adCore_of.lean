-- Prove2me | Theorems.hex_49.hex_dd.Thm_UpperTheory_Gal_W2_adCore_of
-- name    : UpperTheory.Gal.W2.adCore_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:35.511084+00:00
-- url     : https://prove2.me/theorems/49dd8cc3-64fc-57b7-8d86-8f761b855974
-- title:
--   W2: ad Core of
-- statement:
--   The W2 construction uses the ad Core of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PAdCore.lean#L122-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PAdCore.lean#L122-L197

import Definitions.hex_79.hex_20.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_PrimeToPIsogenyOfAdelicEndoPreservingLattice
import Definitions.hex_1f.hex_fa.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FormScalarOfAdelicEndoPreservingLattice
import Definitions.hex_f3.hex_a8.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsUnitTrivOfSimilitudeFactor
import Definitions.hex_42.hex_f3.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_OneTmulMemCompletedLatticeIff
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsRationalEquivOfIsPlace
import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_00.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLattice
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PAdCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2
open GlobalTheory.AdelicSim
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p}

theorem UpperTheory.Gal.W2.adCore_of : AdCore := by sorry
