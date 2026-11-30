-- Prove2me | Theorems.hex_4c.hex_61.Thm_GlobalTheory_Dec_FormF_eigConj
-- name    : GlobalTheory.Dec.FormF.eigConj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:42:40.879432+00:00
-- url     : https://prove2.me/theorems/4c61b6c4-49b6-5169-8034-5a79861b5be1
-- title:
--   Form F: eig Conj
-- statement:
--   The Form F construction uses the eig Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceTransposePow.lean#L484-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceTransposePow.lean#L484-L507

import Mathlib
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarOfMultOne
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothAddSmul
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.FormF
variable {n : ℕ}

theorem GlobalTheory.Dec.FormF.eigConj : ∀ (n : ℕ) (ε : Fin n → Bool) (χ : Fin n → ℂ) (f : Matrix (Fin n) (Fin n) ℂ → ℂ), SmoothOnG ε f → IsZEigen ε χ f → SmoothOnG ε (fun x => f (x.map star)) ∧ IsZEigen ε (fun a => -χ a) (fun x => f (x.map star)) := by sorry
