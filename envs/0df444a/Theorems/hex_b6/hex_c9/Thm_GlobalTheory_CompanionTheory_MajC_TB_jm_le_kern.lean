-- Prove2me | Theorems.hex_b6.hex_c9.Thm_GlobalTheory_CompanionTheory_MajC_TB_jm_le_kern
-- name    : GlobalTheory.CompanionTheory.MajC.TB.jm_le_kern
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:53.41787+00:00
-- url     : https://prove2.me/theorems/b6c933f6-c3a8-5506-a7de-75678c4f4980
-- title:
--   TB: jm le kern
-- statement:
--   The TB construction uses the jm le kern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantFiberBound.lean#L71-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantFiberBound.lean#L71-L91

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

theorem GlobalTheory.CompanionTheory.MajC.TB.jm_le_kern {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 2 * ε ≤ N) (h : M22) (a b t : ℂ) (ha : a ≠ 0)
    (hD : 0 < dt h) (hE : 0 < ‖eta h‖) :
    jm N h t a b ≤ (dt h ^ 2 * ‖eta h‖ ^ 2)⁻¹ * (dt h * ‖eta h‖ ^ 2 / ‖a‖) ^ ε *
        ((1 + ‖h‖) ^ N)⁻¹ * ((1 + ‖b‖ * ‖eta h‖) ^ N)⁻¹ * kern (2 * ε) (√(‖a‖ * dt h)) t := by sorry
