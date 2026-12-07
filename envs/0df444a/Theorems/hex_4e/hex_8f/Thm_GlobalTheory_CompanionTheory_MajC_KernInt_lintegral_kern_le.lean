-- Prove2me | Theorems.hex_4e.hex_8f.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_lintegral_kern_le
-- name    : GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_kern_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:17.197376+00:00
-- url     : https://prove2.me/theorems/4e8f9aee-27af-5136-a909-5dfbfb06105d
-- title:
--   Kern Int: lintegral kern le
-- statement:
--   The Kern Int construction uses the lintegral kern le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L87-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBound.lean#L87-L113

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

theorem GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_kern_le : ∀ s : ℝ, 0 < s → ∃ K : ℝ, 0 ≤ K ∧ ∀ T₀ : ℝ, 0 < T₀ →
    ∫⁻ z : ℂ, ENNReal.ofReal (kern s T₀ z) ≤ ENNReal.ofReal K := by sorry
