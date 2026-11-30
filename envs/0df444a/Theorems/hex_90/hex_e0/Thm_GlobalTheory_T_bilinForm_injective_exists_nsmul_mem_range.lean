-- Prove2me | Theorems.hex_90.hex_e0.Thm_GlobalTheory_T_bilinForm_injective_exists_nsmul_mem_range
-- name    : GlobalTheory.T.bilinForm_injective_exists_nsmul_mem_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:14:53.270512+00:00
-- url     : https://prove2.me/theorems/90e04f74-536a-4316-96ec-01f4bd509ef6
-- title:
--   T: bilin Form injective exists nsmul mem range
-- statement:
--   The T construction uses the bilin Form injective exists nsmul mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BilinFormInjectiveExistsNsmulMemRangeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BilinFormInjectiveExistsNsmulMemRangeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_01.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BilinFormInjectiveExistsNsmulMemRange
import Mathlib
import Definitions.hex_95.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BilinFormInjectiveExistsNsmulMemRangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bilinForm_injective_exists_nsmul_mem_range : ∀ (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (EF : LinearMap.BilinForm ℤ La), Function.Injective EF → ∃ e : ℕ, 0 < e ∧ ∀ f : La →ₗ[ℤ] ℤ, ∃ x, EF x = e • f := by sorry
