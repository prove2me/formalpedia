-- Prove2me | Theorems.hex_ae.hex_e5.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_hasFDerivAt_det
-- name    : GlobalTheory.CompanionTheory.DInt2.Drho.hasFDerivAt_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:18.991977+00:00
-- url     : https://prove2.me/theorems/aee5b38a-3817-527c-b859-81e9676ecc48
-- title:
--   Drho: has FDeriv At det
-- statement:
--   The Drho construction uses the has FDeriv At det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L92-L101

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.Drho

theorem GlobalTheory.CompanionTheory.DInt2.Drho.hasFDerivAt_det (h : M22) :
    HasFDerivAt (fun x : M22 => (((Matrix.of x).det : ℝ) : ℂ)) (detC h) h := by sorry
