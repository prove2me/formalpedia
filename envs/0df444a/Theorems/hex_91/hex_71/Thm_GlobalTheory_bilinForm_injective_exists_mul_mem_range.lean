-- Prove2me | Theorems.hex_91.hex_71.Thm_GlobalTheory_bilinForm_injective_exists_mul_mem_range
-- name    : GlobalTheory.bilinForm_injective_exists_mul_mem_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:56.580944+00:00
-- url     : https://prove2.me/theorems/91710b22-9561-4e52-9ea4-f5cac14e6c13
-- title:
--   Global Theory: bilin Form injective exists mul mem range
-- statement:
--   The Global Theory construction uses the bilin Form injective exists mul mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BilinFormInjectiveExistsNsmulMemRange.lean#L7-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BilinFormInjectiveExistsNsmulMemRange.lean#L7-L42

import Mathlib
import Definitions.hex_01.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BilinFormInjectiveExistsNsmulMemRange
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

theorem GlobalTheory.bilinForm_injective_exists_mul_mem_range (La : Type) [AddCommGroup La]
    [Module.Free ℤ La] [Module.Finite ℤ La] (EF : LinearMap.BilinForm ℤ La)
    (hEF : Function.Injective EF) :
    ∃ e : ℕ, 0 < e ∧ ∀ f : La →ₗ[ℤ] ℤ, ∃ x, EF x = e • f := by sorry
