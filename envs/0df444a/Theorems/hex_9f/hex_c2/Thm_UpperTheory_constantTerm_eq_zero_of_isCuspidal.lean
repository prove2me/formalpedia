-- Prove2me | Theorems.hex_9f.hex_c2.Thm_UpperTheory_constantTerm_eq_zero_of_isCuspidal
-- name    : UpperTheory.constantTerm_eq_zero_of_isCuspidal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:17:13.382064+00:00
-- url     : https://prove2.me/theorems/9fc2f413-18cf-476e-ae04-50c502413e38
-- title:
--   Upper Theory: constant Term eq zero of is Cuspidal
-- statement:
--   The Upper Theory construction uses the constant Term eq zero of is Cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConstantTermEqZeroOfIsCuspidal.lean#L5-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConstantTermEqZeroOfIsCuspidal.lean#L5-L17

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb
open MeasureTheory

theorem UpperTheory.constantTerm_eq_zero_of_isCuspidal :
    UpperTheory.V.Fb.CuspTo := by sorry
