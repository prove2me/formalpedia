-- Prove2me | Theorems.hex_ac.hex_a7.Thm_GroundTheory_FunctionField_Place_sum_ord_mul_deg_le
-- name    : GroundTheory.FunctionField.Place.sum_ord_mul_deg_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:46:28.344357+00:00
-- url     : https://prove2.me/theorems/aca75c46-c2b2-403d-916d-f90d16d6e80f
-- title:
--   Place: sum ord mul deg le
-- statement:
--   The Place construction uses the sum ord mul deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L156-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L156-L308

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

theorem GroundTheory.FunctionField.Place.sum_ord_mul_deg_le {x : K} (hx : Transcendental k x) (S : Finset (Place k K))
    (hS : ∀ v ∈ S, 0 < v.ord x) :
    ∑ v ∈ S, (v.ord x).toNat * v.deg ≤ Module.finrank (IntermediateField.adjoin k {x}) K := by sorry
