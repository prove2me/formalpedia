-- Prove2me | Theorems.hex_b5.hex_fa.Thm_UpperTheory_Gal_W2_Seed_pAtPEx
-- name    : UpperTheory.Gal.W2.Seed.pAtPEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:15:28.172545+00:00
-- url     : https://prove2.me/theorems/b5fab8c8-e1d3-5491-b5a9-ca1af32a0b9c
-- title:
--   Seed: p At PEx
-- statement:
--   The Seed construction uses the p At PEx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/PAtPEx.lean#L6-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/PAtPEx.lean#L6-L23

import Mathlib
import Definitions.hex_41.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_CodiffUnit
import Definitions.hex_3a.hex_b6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_PAtPEx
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

theorem UpperTheory.Gal.W2.Seed.pAtPEx :
    KqEx → UEx → OrbEx → LiftEx → AtPEx := by sorry
