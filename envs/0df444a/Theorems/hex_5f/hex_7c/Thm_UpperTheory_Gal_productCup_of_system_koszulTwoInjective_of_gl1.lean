-- Prove2me | Theorems.hex_5f.hex_7c.Thm_UpperTheory_Gal_productCup_of_system_koszulTwoInjective_of_gl1
-- name    : UpperTheory.Gal.productCup_of_system.koszulTwoInjective_of_gl1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:39:56.577984+00:00
-- url     : https://prove2.me/theorems/5f7c896e-9637-5051-91a8-c17d2ffbf162
-- title:
--   product Cup of system: koszul Two Injective of gl1
-- statement:
--   The product Cup of system construction uses the koszul Two Injective of gl1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KoszulTwoInjectiveOfGl1.lean#L28-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KoszulTwoInjectiveOfGl1.lean#L28-L128

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_01.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulTwoInjectiveOfGl1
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

theorem UpperTheory.Gal.productCup_of_system.koszulTwoInjective_of_gl1 :
    FiltrationBoundaryCriterion → SubQEx → KoszulBoundaryOfComponentMemIdeal := by sorry
