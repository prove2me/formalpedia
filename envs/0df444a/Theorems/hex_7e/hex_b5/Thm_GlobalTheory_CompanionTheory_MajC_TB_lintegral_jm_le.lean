-- Prove2me | Theorems.hex_7e.hex_b5.Thm_GlobalTheory_CompanionTheory_MajC_TB_lintegral_jm_le
-- name    : GlobalTheory.CompanionTheory.MajC.TB.lintegral_jm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:30.238297+00:00
-- url     : https://prove2.me/theorems/7eb57f02-ad87-5f57-8f34-01df41628328
-- title:
--   TB: lintegral jm le
-- statement:
--   The TB construction uses the lintegral jm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantFiberBound.lean#L93-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantFiberBound.lean#L93-L120

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_5c.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.TB

theorem GlobalTheory.CompanionTheory.MajC.TB.lintegral_jm_le : ∀ (ε K : ℝ), 0 < ε → 0 ≤ K →
    (∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern (2 * ε) T₀ z) ≤ ENNReal.ofReal K) →
    ∀ N : ℕ, 2 * ε ≤ N → ∀ (h : M22) (a b : ℂ), a ≠ 0 → 0 < dt h → 0 < ‖eta h‖ →
    ∫⁻ t : ℂ, ENNReal.ofReal (jm N h t a b) ≤
      ENNReal.ofReal (K * ‖a‖ ^ (-ε) * dt h ^ (-2 + ε) * ‖eta h‖ ^ (-2 + 2 * ε) *
        ((1 + ‖h‖) ^ N)⁻¹ * ((1 + ‖b‖ * ‖eta h‖) ^ N)⁻¹) := by sorry
