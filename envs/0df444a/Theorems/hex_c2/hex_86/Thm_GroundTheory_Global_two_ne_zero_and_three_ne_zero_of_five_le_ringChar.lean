-- Prove2me | Theorems.hex_c2.hex_86.Thm_GroundTheory_Global_two_ne_zero_and_three_ne_zero_of_five_le_ringChar
-- name    : GroundTheory.Global.two_ne_zero_and_three_ne_zero_of_five_le_ringChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:39:45.501513+00:00
-- url     : https://prove2.me/theorems/c286e128-6f6c-5392-bc98-5606a8920441
-- title:
--   Global: two ne zero and three ne zero of five le ring Char
-- statement:
--   The Global construction uses the two ne zero and three ne zero of five le ring Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismLift.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismLift.lean#L43-L49

import Mathlib
import Definitions.hex_88.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNumberField
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open Polynomial NumberField IsDedekindDomain IsLocalRing

theorem GroundTheory.Global.two_ne_zero_and_three_ne_zero_of_five_le_ringChar {k : Type*} [Field k]
    (h : 5 ≤ ringChar k) : (2 : k) ≠ 0 ∧ (3 : k) ≠ 0 := by sorry
