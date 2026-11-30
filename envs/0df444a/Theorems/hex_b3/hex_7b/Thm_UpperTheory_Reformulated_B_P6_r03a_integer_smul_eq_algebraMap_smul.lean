-- Prove2me | Theorems.hex_b3.hex_7b.Thm_UpperTheory_Reformulated_B_P6_r03a_integer_smul_eq_algebraMap_smul
-- name    : UpperTheory.Reformulated.B.P6.r03a.integer_smul_eq_algebraMap_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:14:47.794376+00:00
-- url     : https://prove2.me/theorems/b37bece7-f5fe-43e3-8168-bc3bd7c93ceb
-- title:
--   r03a: integer smul eq algebra Map smul
-- statement:
--   The r03a construction uses the integer smul eq algebra Map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/IntegerSmulEqAlgebraMapSmul.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/IntegerSmulEqAlgebraMapSmul.lean#L5-L8

import Mathlib
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r03a

theorem UpperTheory.Reformulated.B.P6.r03a.integer_smul_eq_algebraMap_smul {K : Type} [Field K] [NumberField K] {n : ℕ}
    (r : NumberField.RingOfIntegers K) (x : Fin n → K) :
    r • x = (algebraMap (NumberField.RingOfIntegers K) K r) • x := by sorry
