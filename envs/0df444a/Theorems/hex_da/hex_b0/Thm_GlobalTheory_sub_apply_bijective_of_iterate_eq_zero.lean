-- Prove2me | Theorems.hex_da.hex_b0.Thm_GlobalTheory_sub_apply_bijective_of_iterate_eq_zero
-- name    : GlobalTheory.sub_apply_bijective_of_iterate_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:21:39.401963+00:00
-- url     : https://prove2.me/theorems/dab0899e-1bac-4ad1-b57e-a5cde24bb10c
-- title:
--   Global Theory: sub apply bijective of iterate eq zero
-- statement:
--   The Global Theory construction uses the sub apply bijective of iterate eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectionExistsUniqueSubMatrixFrobeniusEq.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectionExistsUniqueSubMatrixFrobeniusEq.lean#L7-L30

import Mathlib
import Definitions.hex_34.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectionExistsUniqueSubMatrixFrobeniusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix

theorem GlobalTheory.sub_apply_bijective_of_iterate_eq_zero {M : Type} [AddCommGroup M] (L : M →+ M) (K : ℕ)
    (hK : ∀ z, (⇑L)^[K] z = 0) : Function.Bijective (fun z => z - L z) := by sorry
