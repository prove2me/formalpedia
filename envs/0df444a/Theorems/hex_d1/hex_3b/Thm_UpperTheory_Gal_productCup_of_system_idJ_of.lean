-- Prove2me | Theorems.hex_d1.hex_3b.Thm_UpperTheory_Gal_productCup_of_system_idJ_of
-- name    : UpperTheory.Gal.productCup_of_system.idJ_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:03:39.637646+00:00
-- url     : https://prove2.me/theorems/d13b3918-4df8-5932-97ad-293771d58ad7
-- title:
--   product Cup of system: id J of
-- statement:
--   The product Cup of system construction uses the id J of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/IdJCriterion.lean#L33-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/IdJCriterion.lean#L33-L71

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedDualRegularFormsFiniteCoverStatement
import Definitions.hex_0e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosureProperties
import Definitions.hex_f2.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IdJCriterion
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

theorem UpperTheory.Gal.productCup_of_system.idJ_of :
    LatOm → LatA → DualForm → IdJ := by sorry
