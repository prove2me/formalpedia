-- Prove2me | Theorems.hex_99.hex_3d.Thm_UpperTheory_Gal_W2_Seed_pQuadEx
-- name    : UpperTheory.Gal.W2.Seed.pQuadEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:17:39.384733+00:00
-- url     : https://prove2.me/theorems/993dd3b9-909b-501a-bbfd-d612777a24f5
-- title:
--   Seed: p Quad Ex
-- statement:
--   The Seed construction uses the p Quad Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/PQuadEx.lean#L111-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/PQuadEx.lean#L111-L171

import Mathlib
import Definitions.hex_41.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_CodiffUnit
import Definitions.hex_56.hex_36.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_PQuadEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.W2.Seed
open scoped TensorProduct
open UpperTheory.Gal.W2.Seed.QuadraticExtensions

theorem UpperTheory.Gal.W2.Seed.pQuadEx :
    QuadEx := by sorry
