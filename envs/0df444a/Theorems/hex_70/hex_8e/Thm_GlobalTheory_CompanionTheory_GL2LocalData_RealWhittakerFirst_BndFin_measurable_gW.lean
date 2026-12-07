-- Prove2me | Theorems.hex_70.hex_8e.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_BndFin_measurable_gW
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.measurable_gW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:20.684687+00:00
-- url     : https://prove2.me/theorems/708e1c95-e2f4-5536-97b3-314669933f84
-- title:
--   Bnd Fin: measurable g W
-- statement:
--   The Bnd Fin construction uses the measurable g W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDet.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDet.lean#L43-L47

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

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.measurable_gW (J : ℕ) (c : ℝ) : Measurable (gW J c) := by sorry
