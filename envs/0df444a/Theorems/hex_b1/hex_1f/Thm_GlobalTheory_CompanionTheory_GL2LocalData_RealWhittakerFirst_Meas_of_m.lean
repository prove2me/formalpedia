-- Prove2me | Theorems.hex_b1.hex_1f.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_of_m
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.of_m
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:20.719082+00:00
-- url     : https://prove2.me/theorems/b11f518a-011c-5a31-9f66-f019e8e106a1
-- title:
--   Meas: of m
-- statement:
--   The Meas construction uses the of m property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealIntegrands.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealIntegrands.lean#L114-L116

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_2a.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealIntegrands
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
variable {α : Type*} [MeasurableSpace α]

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.of_m : MM fun q : M22 × Yc => (Matrix.of q.1 : Mt) := by sorry
