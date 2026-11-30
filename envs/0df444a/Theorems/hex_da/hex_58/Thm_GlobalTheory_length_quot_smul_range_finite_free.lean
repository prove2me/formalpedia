-- Prove2me | Theorems.hex_da.hex_58.Thm_GlobalTheory_length_quot_smul_range_finite_free
-- name    : GlobalTheory.length_quot_smul_range_finite_free
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:35.286371+00:00
-- url     : https://prove2.me/theorems/da580293-bfdc-4c14-bfba-e8ff086508e5
-- title:
--   Global Theory: length quot smul range finite free
-- statement:
--   The Global Theory construction uses the length quot smul range finite free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientScalarMul.lean#L6-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientScalarMul.lean#L6-L29

import Mathlib
import Definitions.hex_e6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientScalarMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
open GlobalTheory

theorem GlobalTheory.length_quot_smul_range_finite_free : ∀ (O M : Type) [CommRing O] [Nontrivial O] [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M] (a : O), Module.length O (M ⧸ LinearMap.range (a • (LinearMap.id : M →ₗ[O] M))) = (Module.finrank O M : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
