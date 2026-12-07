-- Prove2me | Theorems.hex_51.hex_7a.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_BndFin_dK_nonneg
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.dK_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:46.110584+00:00
-- url     : https://prove2.me/theorems/517ad8de-940e-56c3-b687-e3ed4ee081c6
-- title:
--   Bnd Fin: d K nonneg
-- statement:
--   The Bnd Fin construction uses the d K nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDet.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDet.lean#L30-L33

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_f2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex
open Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.dK_nonneg (β K : ℝ) {N : ℝ} (hN : 0 ≤ N) (d : ℝ) : 0 ≤ dK β K N d := by sorry
