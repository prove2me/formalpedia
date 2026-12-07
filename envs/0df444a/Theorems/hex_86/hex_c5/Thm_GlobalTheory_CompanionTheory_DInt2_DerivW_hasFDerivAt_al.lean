-- Prove2me | Theorems.hex_86.hex_c5.Thm_GlobalTheory_CompanionTheory_DInt2_DerivW_hasFDerivAt_al
-- name    : GlobalTheory.CompanionTheory.DInt2.DerivW.hasFDerivAt_al
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:51:05.649626+00:00
-- url     : https://prove2.me/theorems/86c5f91f-2e91-574a-85c7-4a74a4dca124
-- title:
--   Deriv W: has FDeriv At al
-- statement:
--   The Deriv W construction uses the has FDeriv At al property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightDifferentiableLogarithmic.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightDifferentiableLogarithmic.lean#L26-L29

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

theorem GlobalTheory.CompanionTheory.DInt2.DerivW.hasFDerivAt_al (h : M22) : HasFDerivAt al (colL 0) h := by sorry
