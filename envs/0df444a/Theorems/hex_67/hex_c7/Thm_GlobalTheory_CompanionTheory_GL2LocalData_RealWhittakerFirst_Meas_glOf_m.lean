-- Prove2me | Theorems.hex_67.hex_c7.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_glOf_m
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.glOf_m
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:38.929228+00:00
-- url     : https://prove2.me/theorems/67c774c1-5120-557c-a48e-39597947f8bd
-- title:
--   Meas: gl Of m
-- statement:
--   The Meas construction uses the gl Of m property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealIntegrands.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealIntegrands.lean#L40-L50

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

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.glOf_m {A : α → Mt} (hA : MM A) : MM fun a => (glOf (A a)).val := by sorry
