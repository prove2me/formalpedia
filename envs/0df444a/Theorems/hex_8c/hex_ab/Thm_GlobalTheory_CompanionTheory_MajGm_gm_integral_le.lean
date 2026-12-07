-- Prove2me | Theorems.hex_8c.hex_ab.Thm_GlobalTheory_CompanionTheory_MajGm_gm_integral_le
-- name    : GlobalTheory.CompanionTheory.MajGm.gm_integral_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:27.213056+00:00
-- url     : https://prove2.me/theorems/8cab2e66-ac5e-595d-8bf4-8dbc19655a61
-- title:
--   Maj Gm: gm integral le
-- statement:
--   The Maj Gm construction uses the gm integral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L165-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L165-L199

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajGm

theorem GlobalTheory.CompanionTheory.MajGm.gm_integral_le : ∀ (ε K : ℝ) (m : ℕ), 0 < ε → 0 ≤ K →
    (∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern ε T₀ z) ≤ ENNReal.ofReal K) →
    3 ≤ m → 2 * ε ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β →
      ∫⁻ h : M22, ENNReal.ofReal (gm ε β m h) ≤ ENNReal.ofReal (C * β ^ (-ε)) := by sorry
