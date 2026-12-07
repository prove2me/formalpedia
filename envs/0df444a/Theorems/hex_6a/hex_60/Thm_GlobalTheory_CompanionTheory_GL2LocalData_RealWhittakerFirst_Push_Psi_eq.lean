-- Prove2me | Theorems.hex_6a.hex_60.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Push_Psi_eq
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push.Psi_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:32.629565+00:00
-- url     : https://prove2.me/theorems/6a60080b-1bf5-5071-b275-8f3b33909a81
-- title:
--   Push: Psi eq
-- statement:
--   The Push construction uses the Psi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean#L37-L50

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_4c.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUR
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push.Psi_eq (ε : Bool) (p : ℝˣ × ℝˣ × ℝ) :
    Psi ε p = ((p.2.1 : ℝ) • uR ε p.2.2, sgE ε * (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2) := by sorry
