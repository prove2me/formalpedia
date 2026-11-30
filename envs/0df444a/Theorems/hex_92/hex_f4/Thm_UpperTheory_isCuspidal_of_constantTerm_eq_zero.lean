-- Prove2me | Theorems.hex_92.hex_f4.Thm_UpperTheory_isCuspidal_of_constantTerm_eq_zero
-- name    : UpperTheory.isCuspidal_of_constantTerm_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:08:50.888646+00:00
-- url     : https://prove2.me/theorems/92f42611-f46e-5c87-9294-28aef0ccae55
-- title:
--   Upper Theory: is Cuspidal of constant Term eq zero
-- statement:
--   The Upper Theory construction uses the is Cuspidal of constant Term eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/IsCuspidalOfConstantTermEqZero.lean#L28-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/IsCuspidalOfConstantTermEqZero.lean#L28-L60

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_1a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsCuspidalOfConstantTermEqZero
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

theorem UpperTheory.isCuspidal_of_constantTerm_eq_zero :
    UpperTheory.V.Fb.CuspOf := by sorry
