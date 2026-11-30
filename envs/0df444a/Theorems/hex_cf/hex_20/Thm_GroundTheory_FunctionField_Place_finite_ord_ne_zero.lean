-- Prove2me | Theorems.hex_cf.hex_20.Thm_GroundTheory_FunctionField_Place_finite_ord_ne_zero
-- name    : GroundTheory.FunctionField.Place.finite_ord_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:01:16.782252+00:00
-- url     : https://prove2.me/theorems/cf20646f-c4a5-4f00-a223-829fb242c8bc
-- title:
--   Place: finite ord ne zero
-- statement:
--   The Place construction uses the finite ord ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L332-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L332-L335

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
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
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]

theorem GroundTheory.FunctionField.Place.finite_ord_ne_zero (x : K) : {v : Place k K | v.ord x ≠ 0}.Finite := by sorry
