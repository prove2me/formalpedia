-- Prove2me | Theorems.hex_cc.hex_2a.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_lintegral_lo
-- name    : GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_lo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:56.680386+00:00
-- url     : https://prove2.me/theorems/cc2a67c2-cb72-573a-8c63-74e4f5128af8
-- title:
--   Kern Int: lintegral lo
-- statement:
--   The Kern Int construction uses the lintegral lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L10-L25

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.KernInt

theorem GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_lo {s T : ℝ} (hs : 0 < s) (hT : 0 < T) :
    ∫⁻ r in Ioc (0 : ℝ) T, ENNReal.ofReal (r ^ (s - 1) * T ^ (-s)) = ENNReal.ofReal (1 / s) := by sorry
