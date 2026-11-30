-- Prove2me | Theorems.hex_99.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_GR_frobeniusChain_carry
-- name    : GlobalTheory.CompanionTheory.Ar.GR.frobeniusChain_carry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:58:20.319235+00:00
-- url     : https://prove2.me/theorems/9961e7ec-6656-5fd4-be30-81550d28cb9e
-- title:
--   GR: frobenius Chain carry
-- statement:
--   The GR construction uses the frobenius Chain carry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FrobeniusChainCarry.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FrobeniusChainCarry.lean#L9-L10

import Mathlib
import Definitions.hex_63.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaCarry
import Definitions.hex_d9.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusChainCarry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR

theorem GlobalTheory.CompanionTheory.Ar.GR.frobeniusChain_carry : ∀ (p f : ℕ), 2 ≤ p → 0 < f → ∀ (y : ℕ → NNReal), (∀ n, y (n + f) = y n) → (∀ n, y n ≤ 1) → (∀ n, y n ^ p ≤ y (n + 1)) → ∀ (e : Fin f → ℕ) (j : ℕ), 2 ≤ ∑ n, e n → (∑ n : Fin f, e n * p ^ (n : ℕ)) ≡ p ^ (j + 1) [MOD (p ^ f - 1)] → ∏ n : Fin f, y n ^ e n ≤ y j ^ p := by sorry
