-- Prove2me | Theorems.hex_ca.hex_cc.Thm_UpperTheory_Gal_W2_isogForm_of
-- name    : UpperTheory.Gal.W2.isogForm_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:19:20.535104+00:00
-- url     : https://prove2.me/theorems/cacc0383-3d7f-5e8f-96eb-d7ad57b162c0
-- title:
--   W2: isog Form of
-- statement:
--   The W2 construction uses the isog Form of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PIsogForm.lean#L145-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PIsogForm.lean#L145-L194

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_1c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntAfIntCast
import Definitions.hex_d7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromP
import Definitions.hex_20.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PIsogForm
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

theorem UpperTheory.Gal.W2.isogForm_of :
    UpperTheory.Gal.W2.RdForm → UpperTheory.Gal.W2.IsogForm := by sorry
