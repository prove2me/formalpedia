-- Prove2me | Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CompanionTheory_EulerThree_rpow_neg_le_half
-- name    : GlobalTheory.CompanionTheory.EulerThree.rpow_neg_le_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:22:50.919281+00:00
-- url     : https://prove2.me/theorems/b4eea05d-1d38-4af1-857b-0c885c05ca02
-- title:
--   Euler Three: rpow neg le half
-- statement:
--   The Euler Three construction uses the rpow neg le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L13-L21

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree

theorem GlobalTheory.CompanionTheory.EulerThree.rpow_neg_le_half {p : ℕ} (hp : 2 ≤ p) {σ : ℝ} (hσ : 1 ≤ σ) :
    (p : ℝ) ^ (-σ) ≤ 1 / 2 := by sorry
