-- Prove2me | Theorems.hex_bc.hex_ed.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_BndFin_DInt_pointwise
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt.pointwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:58.50066+00:00
-- url     : https://prove2.me/theorems/bced5cf5-c242-5b24-aa12-927668ba6cfe
-- title:
--   DInt: pointwise
-- statement:
--   The DInt construction uses the pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelPowerScaling.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelPowerScaling.lean#L55-L71

import Mathlib
import Definitions.hex_f2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet
import Definitions.hex_a1.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelPowerScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt.pointwise (β K : ℝ) {N : ℝ} (hN : 0 < N) (d : ℝ) :
    ENNReal.ofReal (d ^ 2)⁻¹ * ENNReal.ofReal (dK β K N d) =
      ENNReal.ofReal (N ^ (β - 2)) * ENNReal.ofReal (gam (β + K - 2) (N⁻¹ * d)) := by sorry
