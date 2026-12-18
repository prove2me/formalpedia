-- Prove2me | Theorems.hex_d7.hex_db.Thm_UpperTheory_Gal_productCup_of_system_zAct_of
-- name    : UpperTheory.Gal.productCup_of_system.zAct_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:58:30.415718+00:00
-- url     : https://prove2.me/theorems/d7dbc79f-5360-55ef-9d61-dead9d9fd311
-- title:
--   product Cup of system: z Act of
-- statement:
--   The product Cup of system construction uses the z Act of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ZActionCriterion.lean#L34-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ZActionCriterion.lean#L34-L102

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_0e.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ZActionCriterion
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

theorem UpperTheory.Gal.productCup_of_system.zAct_of :
    PCup → PTheta → PCmp → PInt → EdgeRel → SysBasic → GoodZ → ZAct := by sorry
