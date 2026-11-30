-- Prove2me | Theorems.hex_ba.hex_e8.Thm_GlobalTheory_T_unitary_lift_commuting_involution
-- name    : GlobalTheory.T.unitary_lift_commuting_involution
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T21:00:47.713194+00:00
-- url     : https://prove2.me/theorems/bae87551-0cf3-42ab-8be2-30cc34ccc5f5
-- title:
--   T: unitary lift commuting involution
-- statement:
--   The T construction uses the unitary lift commuting involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryLiftCommutingInvolutionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryLiftCommutingInvolutionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c0.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftCommutingInvolution
import Mathlib
import Definitions.hex_2c.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftCommutingInvolutionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_lift_commuting_involution : ∀ {n D m : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (J' : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin n) (Fin D) ℂ) (R : Matrix (Fin n) (Fin m) ℂ), J * J = 1 → Jᴴ = J → Cᴴ * C = 1 → Cᴴ * J * C = 0 → Rᴴ * R = 1 → J * R = R * J' → Cᴴ * R = 0 → C * Cᴴ + J * C * Cᴴ * J + R * Rᴴ = 1 → ∀ k₀ ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ kR ∈ Matrix.unitaryGroup (Fin m) ℂ, kR * J' = J' * kR → ∃ k ∈ Matrix.unitaryGroup (Fin n) ℂ, k * J = J * k ∧ k * C = C * k₀ ∧ kᴴ * C = C * k₀ᴴ ∧ kᴴ * R = R * kRᴴ ∧ kᴴ * (J * C) = (J * C) * k₀ᴴ := by sorry
