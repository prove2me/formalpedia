-- Prove2me | Theorems.hex_cf.hex_45.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Push_rotR_val
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push.rotR_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:20.969313+00:00
-- url     : https://prove2.me/theorems/cf453d26-0d35-5e5f-a85b-1ec15af3579e
-- title:
--   Push: rot R val
-- statement:
--   The Push construction uses the rot R val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean#L18-L25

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

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push.rotR_val (θ : ℝ) :
    (rotR θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by sorry
