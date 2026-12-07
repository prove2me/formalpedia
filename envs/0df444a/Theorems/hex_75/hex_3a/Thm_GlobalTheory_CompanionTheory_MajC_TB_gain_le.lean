-- Prove2me | Theorems.hex_75.hex_3a.Thm_GlobalTheory_CompanionTheory_MajC_TB_gain_le
-- name    : GlobalTheory.CompanionTheory.MajC.TB.gain_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:08.186922+00:00
-- url     : https://prove2.me/theorems/753ab43f-5254-56c4-aac8-adfbfeeac585
-- title:
--   TB: gain le
-- statement:
--   The TB construction uses the gain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantFiberBound.lean#L10-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantFiberBound.lean#L10-L61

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

theorem GlobalTheory.CompanionTheory.MajC.TB.gain_le {ε A D E T : ℝ} {N : ℕ} (hε : 0 < ε) (hN : 2 * ε ≤ N) (hA : 0 < A) (hD : 0 < D)
    (hE : 0 < E) (hT : 0 < T) :
    (T * E / (A + T * E)) ^ N * ((1 + T / (D * E)) ^ N)⁻¹ ≤
      (D * E ^ 2 / A) ^ ε * min ((T / √(A * D)) ^ (2 * ε)) ((√(A * D) / T) ^ (2 * ε)) := by sorry
