-- Prove2me | Theorems.hex_4c.hex_8d.Thm_GlobalTheory_CompanionTheory_MajC_radial_bound
-- name    : GlobalTheory.CompanionTheory.MajC.radial_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:54.885092+00:00
-- url     : https://prove2.me/theorems/4c8d23e4-cef8-50d2-ba54-34f31eec9eef
-- title:
--   Maj C: radial bound
-- statement:
--   The Maj C construction uses the radial bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantLeSumSwap.lean#L25-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantLeSumSwap.lean#L25-L65

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC

theorem GlobalTheory.CompanionTheory.MajC.radial_bound (ε β r : ℝ) (N : ℕ) (hε : 0 < ε) (hβ : 0 < β) (hr : 0 < r)
    (hN : 2 * ε ≤ N) :
    r ^ (-(2 + ε)) * ((1 + β / r) ^ N)⁻¹ ≤
      β ^ (-ε) * ((r ^ 2)⁻¹ * min ((r / β) ^ ε) ((β / r) ^ ε)) := by sorry
