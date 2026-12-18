-- Prove2me | Theorems.hex_52.hex_8b.Thm_UpperTheory_Gal_productCup_of_system_omLoc_of
-- name    : UpperTheory.Gal.productCup_of_system.omLoc_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:07:36.534388+00:00
-- url     : https://prove2.me/theorems/528b81b2-0b84-57c3-b519-ca9ca72e80e8
-- title:
--   product Cup of system: om Loc of
-- statement:
--   The product Cup of system construction uses the om Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/POmLoc.lean#L85-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/POmLoc.lean#L85-L108

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_4b.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_POmLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.omLoc_of :
    OmLoc := by sorry
