-- Prove2me | Theorems.hex_d6.hex_74.Thm_GlobalTheory_T_norm_pow_prime_pow_sub_one_of_norm_sub_one
-- name    : GlobalTheory.T.norm_pow_prime_pow_sub_one_of_norm_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:33:36.272825+00:00
-- url     : https://prove2.me/theorems/d67439c3-b37b-5aa0-a91d-414d42fbcb34
-- title:
--   T: norm pow prime pow sub one of norm sub one
-- statement:
--   The T construction uses the norm pow prime pow sub one of norm sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormPowPrimePowSubOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormPowPrimePowSubOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowPrimePowSubOne
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowPrimePowSubOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_pow_prime_pow_sub_one_of_norm_sub_one : ∀ (l : ℕ) [Fact l.Prime] (u : ℤ_[l]) (k : ℕ), 2 ≤ k → ‖u - 1‖ = ‖((l : ℕ) : ℤ_[l])‖ ^ k → ∀ n : ℕ, ‖u ^ l ^ n - 1‖ = ‖((l : ℕ) : ℤ_[l])‖ ^ (k + n) := by sorry
