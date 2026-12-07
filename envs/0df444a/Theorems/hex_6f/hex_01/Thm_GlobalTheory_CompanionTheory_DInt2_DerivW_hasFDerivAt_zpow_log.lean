-- Prove2me | Theorems.hex_6f.hex_01.Thm_GlobalTheory_CompanionTheory_DInt2_DerivW_hasFDerivAt_zpow_log
-- name    : GlobalTheory.CompanionTheory.DInt2.DerivW.hasFDerivAt_zpow_log
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:36.19093+00:00
-- url     : https://prove2.me/theorems/6f0138f2-1c72-5b7d-9006-efaa8ef27031
-- title:
--   Deriv W: has FDeriv At zpow log
-- statement:
--   The Deriv W construction uses the has FDeriv At zpow log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightDifferentiableLogarithmic.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightDifferentiableLogarithmic.lean#L60-L68

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_6f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.DerivW

theorem GlobalTheory.CompanionTheory.DInt2.DerivW.hasFDerivAt_zpow_log {f : M22 → ℂ} {f' : M22 →L[ℝ] ℂ} {x : M22}
    (hf : HasFDerivAt f f' x) (n : ℤ) (h0 : f x ≠ 0) :
    HasFDerivAt (fun y => f y ^ n) ((f x ^ n * ((n : ℂ) / f x)) • f') x := by sorry
