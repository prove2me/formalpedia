-- Prove2me | Theorems.hex_b1.hex_ff.Thm_GlobalTheory_T_haarComplexGLMatrices_conj_and_singular_null
-- name    : GlobalTheory.T.haarComplexGLMatrices_conj_and_singular_null
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:37:50.323454+00:00
-- url     : https://prove2.me/theorems/b1ff6ff9-9202-53d1-b58e-e43946340afc
-- title:
--   T: haar Complex GLMatrices conj and singular null
-- statement:
--   The T construction uses the haar Complex GLMatrices conj and singular null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarComplexGLMatricesConjAndSingularNullStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarComplexGLMatricesConjAndSingularNullStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNull
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_39.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNullStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haarComplexGLMatrices_conj_and_singular_null : ∀ j : ℕ, MeasurePreserving (fun (x : Fin j → Fin j → ℂ) (r s : Fin j) => starRingEnd ℂ (x r s)) (haarLoc j) (haarLoc j) ∧ haarLoc j {x | (Matrix.of x).det = 0} = 0 := by sorry
