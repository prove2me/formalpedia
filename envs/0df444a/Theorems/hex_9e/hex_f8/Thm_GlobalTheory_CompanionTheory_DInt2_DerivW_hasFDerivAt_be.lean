-- Prove2me | Theorems.hex_9e.hex_f8.Thm_GlobalTheory_CompanionTheory_DInt2_DerivW_hasFDerivAt_be
-- name    : GlobalTheory.CompanionTheory.DInt2.DerivW.hasFDerivAt_be
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:56.955801+00:00
-- url     : https://prove2.me/theorems/9ef86dd2-1514-5681-8e6e-72878f3693b8
-- title:
--   Deriv W: has FDeriv At be
-- statement:
--   The Deriv W construction uses the has FDeriv At be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightDifferentiableLogarithmic.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightDifferentiableLogarithmic.lean#L31-L34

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

theorem GlobalTheory.CompanionTheory.DInt2.DerivW.hasFDerivAt_be (h : M22) : HasFDerivAt be (colL 1) h := by sorry
