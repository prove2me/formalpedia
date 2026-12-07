-- Prove2me | Theorems.hex_77.hex_f2.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Push_hIw_val
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push.hIw_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:32.59187+00:00
-- url     : https://prove2.me/theorems/77f2ff69-bea5-5df7-bb9b-9c891c516405
-- title:
--   Push: h Iw val
-- statement:
--   The Push construction uses the h Iw val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean#L27-L35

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

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push.hIw_val (ε : Bool) (p : ℝˣ × ℝˣ × ℝ) :
    (hIw ε p).val = !![((p.1 : ℝ) * p.2.1) * Real.cos p.2.2, ((p.1 : ℝ) * p.2.1) * Real.sin p.2.2 * sgE ε;
      -((p.2.1 : ℝ) * Real.sin p.2.2), (p.2.1 : ℝ) * Real.cos p.2.2 * sgE ε] := by sorry
