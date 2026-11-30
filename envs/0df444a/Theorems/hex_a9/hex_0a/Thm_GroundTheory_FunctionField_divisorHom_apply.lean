-- Prove2me | Theorems.hex_a9.hex_0a.Thm_GroundTheory_FunctionField_divisorHom_apply
-- name    : GroundTheory.FunctionField.divisorHom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:48:06.379049+00:00
-- url     : https://prove2.me/theorems/a90a6243-546d-5fef-9dc4-4e529636a2cb
-- title:
--   Function Field: divisor Hom apply
-- statement:
--   The Function Field construction uses the divisor Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L95-L96

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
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
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
variable [IsFunctionField k K]

theorem GroundTheory.FunctionField.divisorHom_apply (x : Kˣ) : divisorHom (Additive.ofMul x) = (divisor (x : K) : Divisor k K) := by sorry
