-- Prove2me | Theorems.hex_a2.hex_dd.Thm_GlobalTheory_Dec_FormF_Rd_conj
-- name    : GlobalTheory.Dec.FormF.Rd_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:42:38.789215+00:00
-- url     : https://prove2.me/theorems/a2dd5528-ef5e-5588-8ee5-3ab7e84a365b
-- title:
--   Form F: Rd conj
-- statement:
--   The Form F construction uses the Rd conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceTransposePow.lean#L263-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceTransposePow.lean#L263-L274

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

theorem GlobalTheory.Dec.FormF.Rd_conj (X : Matrix (Fin n) (Fin n) ℂ) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (c : ℂ) (g : Matrix (Fin n) (Fin n) ℂ) :
    Rd X (fun x => c * f (x.map star)) g = c * Rd (X.map star) f (g.map star) := by sorry
