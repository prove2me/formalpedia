-- Prove2me | Theorems.hex_9b.hex_fb.Thm_GroundTheory_FunctionField_Place_ne_zero_of_ord_ne_zero
-- name    : GroundTheory.FunctionField.Place.ne_zero_of_ord_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:29:53.709805+00:00
-- url     : https://prove2.me/theorems/9bfbb21c-93b9-5dc3-a537-a5bd5b91ae89
-- title:
--   Place: ne zero of ord ne zero
-- statement:
--   The Place construction uses the ne zero of ord ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Approximation.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Approximation.lean#L30-L32

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open GroundTheory.FunctionField.Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

theorem GroundTheory.FunctionField.Place.ne_zero_of_ord_ne_zero (v : Place k K) {x : K} (h : v.ord x ≠ 0) : x ≠ 0 := by sorry
