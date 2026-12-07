-- Prove2me | Theorems.hex_6e.hex_4e.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_norm_Wm
-- name    : GlobalTheory.CompanionTheory.DInt2.WMaj.norm_Wm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:35.08037+00:00
-- url     : https://prove2.me/theorems/6e4ed855-ff09-5705-98ea-5ade4e90c7d2
-- title:
--   WMaj: norm Wm
-- statement:
--   The WMaj construction uses the norm Wm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightMajorantBound.lean#L43-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightMajorantBound.lean#L43-L99

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_bd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.WMaj

theorem GlobalTheory.CompanionTheory.DInt2.WMaj.norm_Wm (k : ℕ) (h : M22) (hΔ : 0 < (Matrix.of h).det) :
    ‖Wm k (Matrix.diagonal ![(1 / 2 : ℝ), 1] * (Matrix.of h)⁻¹)‖ =
      (1 / 2 * ((Matrix.of h).det)⁻¹) ^ ((2 * (k : ℝ) - 1) / 2) *
        (‖al h‖ / (Matrix.of h).det) ^ (-(2 * (k : ℤ) - 1)) * Real.exp (-(Real.pi * uu h)) := by sorry
