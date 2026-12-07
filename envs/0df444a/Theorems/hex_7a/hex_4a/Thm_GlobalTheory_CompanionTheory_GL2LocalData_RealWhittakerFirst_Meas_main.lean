-- Prove2me | Theorems.hex_7a.hex_4a.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_main
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:27.22378+00:00
-- url     : https://prove2.me/theorems/7a4aeaa2-114f-504f-b195-29ec8fc14c7b
-- title:
--   Meas: main
-- statement:
--   The Meas construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealIntegrands.lean#L118-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealIntegrands.lean#L118-L133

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

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.main (k : ℕ) (n : ℤ) (s : ℂ) :
    Measurable (fun q : M22 × Yc => Uf k n s (sec2 q.2) (Matrix.of q.1)) ∧
    Measurable (fun q : M22 × Yc => Vf k n s (sec2 q.2) (Matrix.of q.1)) := by sorry
