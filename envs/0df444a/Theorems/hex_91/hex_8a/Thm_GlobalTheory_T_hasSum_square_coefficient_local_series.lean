-- Prove2me | Theorems.hex_91.hex_8a.Thm_GlobalTheory_T_hasSum_square_coefficient_local_series
-- name    : GlobalTheory.T.hasSum_square_coefficient_local_series
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:14.724482+00:00
-- url     : https://prove2.me/theorems/918aa2c2-58c3-537c-8a18-f3820abec54d
-- title:
--   T: has Sum square coefficient local series
-- statement:
--   The T construction uses the has Sum square coefficient local series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumSquareCoefficientLocalSeriesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumSquareCoefficientLocalSeriesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_00.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumSquareCoefficientLocalSeries
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_aa.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumSquareCoefficientLocalSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasSum_square_coefficient_local_series : E2a → E2b → ∀ (k N : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), IsEig k N χ a → 1 ≤ k → ∀ p : ℕ, p.Prime → ∀ α β y s : ℂ, α ≠ 0 → β ≠ 0 → α + β = a p → α * β = χ p * (p : ℂ) ^ (k - 1) → ‖α / β‖ = 1 → ‖y‖ ≤ 1 → 0 < s.re → HasSum (fun j : ℕ => (χ p)⁻¹ ^ j * a (p ^ (2 * j)) * (y * (p : ℂ) ^ (-(s + k - 1))) ^ j) ((1 - (y * (p : ℂ) ^ (-s)) ^ 2) * ((1 - α / β * (y * (p : ℂ) ^ (-s)))⁻¹ * (1 - y * (p : ℂ) ^ (-s))⁻¹ * (1 - (α / β)⁻¹ * (y * (p : ℂ) ^ (-s)))⁻¹)) := by sorry
