-- Prove2me | Theorems.hex_91.hex_e3.Thm_UpperTheory_Gal_productCup_of_system_kSub_of
-- name    : UpperTheory.Gal.productCup_of_system.kSub_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:38:09.64474+00:00
-- url     : https://prove2.me/theorems/91e3c131-fdf6-5704-ae76-194647d5478e
-- title:
--   product Cup of system: k Sub of
-- statement:
--   The product Cup of system construction uses the k Sub of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KSubOf.lean#L6-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KSubOf.lean#L6-L52

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KSubOf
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

theorem UpperTheory.Gal.productCup_of_system.kSub_of :
    FiltrationBoundaryCriterion → SubQEx → KSub := by sorry
