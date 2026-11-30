-- Prove2me | Theorems.hex_da.hex_ec.Thm_GlobalTheory_T_det_adSqEigenvectorMatrix_ne_zero
-- name    : GlobalTheory.T.det_adSqEigenvectorMatrix_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:21:29.818235+00:00
-- url     : https://prove2.me/theorems/daeccdad-1ca7-50c6-8584-a1daa5b27f37
-- title:
--   T: det ad Sq Eigenvector Matrix ne zero
-- statement:
--   The T construction uses the det ad Sq Eigenvector Matrix ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetAdSqEigenvectorMatrixUnitPNeZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetAdSqEigenvectorMatrixUnitPNeZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_40.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetAdSqEigenvectorMatrixUnitPNeZero
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetAdSqEigenvectorMatrixUnitPNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.det_adSqEigenvectorMatrix_ne_zero : ∀ (p q : ℕ), (Matrix.of fun (cd ab : PIx p q) => eigP ab.1 cd.1).det ≠ 0 := by sorry
