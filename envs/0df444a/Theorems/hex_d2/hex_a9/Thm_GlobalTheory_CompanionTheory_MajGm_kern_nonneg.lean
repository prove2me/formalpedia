-- Prove2me | Theorems.hex_d2.hex_a9.Thm_GlobalTheory_CompanionTheory_MajGm_kern_nonneg
-- name    : GlobalTheory.CompanionTheory.MajGm.kern_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:19.837742+00:00
-- url     : https://prove2.me/theorems/d2a9f92b-2190-5034-aab2-6b2aac7e6fa3
-- title:
--   Maj Gm: kern nonneg
-- statement:
--   The Maj Gm construction uses the kern nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L25-L30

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

theorem GlobalTheory.CompanionTheory.MajGm.kern_nonneg (s T : ℝ) (hT : 0 < T) (z : ℂ) : 0 ≤ kern s T z := by sorry
