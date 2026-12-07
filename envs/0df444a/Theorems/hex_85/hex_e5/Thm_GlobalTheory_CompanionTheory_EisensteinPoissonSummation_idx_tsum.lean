-- Prove2me | Theorems.hex_85.hex_e5.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_idx_tsum
-- name    : GlobalTheory.CompanionTheory.EisensteinPoissonSummation.idx_tsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:51.519827+00:00
-- url     : https://prove2.me/theorems/85e52547-6c93-559b-a263-d230e34218e2
-- title:
--   Eisenstein Poisson Summation: idx tsum
-- statement:
--   The Eisenstein Poisson Summation construction uses the idx tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L94-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L94-L158

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_b2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCuspZeroFourierExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisensteinPoissonSummation

theorem GlobalTheory.CompanionTheory.EisensteinPoissonSummation.idx_tsum (M : ℕ) (hM : 2 ∣ M) (hM0 : M ≠ 0) (b : ℕ → ℂ) (G : ℕ → ℤ → ℂ) (B : ℝ)
    (hb0 : ∀ d : ℕ, ¬ Nat.Coprime d M → b d = 0)
    (hbs : Summable fun d : ℕ => ‖b d‖ * (d : ℝ) ^ 2)
    (hG : ∀ d : ℕ, 0 < d →
      (Summable fun c' : ℤ => ‖if IsCoprime c' (d : ℤ) then G d c' else 0‖) ∧
      ∑' c' : ℤ, ‖if IsCoprime c' (d : ℤ) then G d c' else 0‖ ≤ (d : ℝ) ^ 2 * B) :
    ∑' p : Idx (4 * M ^ 2), b p.1.1 * G p.1.1 p.1.2 =
      ∑' d : ℕ, b d * ∑' c' : ℤ, if IsCoprime c' (d : ℤ) then G d c' else 0 := by sorry
