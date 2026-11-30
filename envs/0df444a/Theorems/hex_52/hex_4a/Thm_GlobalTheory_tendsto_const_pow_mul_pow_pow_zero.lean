-- Prove2me | Theorems.hex_52.hex_4a.Thm_GlobalTheory_tendsto_const_pow_mul_pow_pow_zero
-- name    : GlobalTheory.tendsto_const_pow_mul_pow_pow_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:09:22.863923+00:00
-- url     : https://prove2.me/theorems/524a5be1-d444-511b-b228-f59740087830
-- title:
--   Global Theory: tendsto const pow mul pow pow zero
-- statement:
--   The Global Theory construction uses the tendsto const pow mul pow pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoConstPowMulPowPowZero.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoConstPowMulPowPowZero.lean#L7-L28

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_c5.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory

theorem GlobalTheory.tendsto_const_pow_mul_pow_pow_zero : ∀ (C r : ℝ) (l : ℕ), 0 ≤ C → 0 ≤ r → r < 1 → 2 ≤ l →
    Tendsto (fun n : ℕ => C ^ n * r ^ (l ^ n)) atTop (𝓝 0) := by sorry
