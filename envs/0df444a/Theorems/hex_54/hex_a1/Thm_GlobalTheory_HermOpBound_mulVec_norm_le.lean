-- Prove2me | Theorems.hex_54.hex_a1.Thm_GlobalTheory_HermOpBound_mulVec_norm_le
-- name    : GlobalTheory.HermOpBound.mulVec_norm_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:51.68681+00:00
-- url     : https://prove2.me/theorems/54a16ce6-2565-5e53-aade-529a9a96b2ab
-- title:
--   Herm Op Bound: mul Vec norm le
-- statement:
--   The Herm Op Bound construction uses the mul Vec norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L75-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L75-L96

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound

theorem GlobalTheory.HermOpBound.mulVec_norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hM : M.IsHermitian)
    (hQ : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re ∧ (star v ⬝ᵥ M *ᵥ v).re ≤ c * ‖v‖ ^ 2)
    (x : Fin n → ℂ) : ‖M *ᵥ x‖ ≤ 4 * n * c * ‖x‖ := by sorry
