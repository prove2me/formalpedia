-- Prove2me | Theorems.hex_71.hex_f4.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_scaled
-- name    : GlobalTheory.CompanionTheory.DInt2.WMaj.scaled
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:18.366909+00:00
-- url     : https://prove2.me/theorems/71f4ea86-7446-513d-8019-b11edb0770ab
-- title:
--   WMaj: scaled
-- statement:
--   The WMaj construction uses the scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightMajorantBound.lean#L109-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightMajorantBound.lean#L109-L130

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

theorem GlobalTheory.CompanionTheory.DInt2.WMaj.scaled (k : ℕ) (hk : 3 ≤ k) (h : M22) (hΔ : 0 < (Matrix.of h).det) :
    (2 : ℝ) ^ ((2 * (k : ℝ) - 1) / 2) *
        (‖Wm k (Matrix.diagonal ![(1 / 2 : ℝ), 1] * (Matrix.of h)⁻¹)‖ *
          |(Matrix.of h).det| ^ (-(3 : ℝ) / 2)) =
      (Matrix.of h).det ^ (k - 1) * ‖al h‖ ^ (-(2 * (k : ℤ) - 1)) *
        Real.exp (-(Real.pi * uu h)) * ((Matrix.of h).det)⁻¹ := by sorry
