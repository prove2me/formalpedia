-- Prove2me | Theorems.hex_d3.hex_55.Thm_GlobalTheory_T_exists_class_degree_one
-- name    : GlobalTheory.T.exists_class_degree_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:25.542847+00:00
-- url     : https://prove2.me/theorems/d355a2df-54e2-5530-ba36-96c8b56f95b3
-- title:
--   T: exists class degree one
-- statement:
--   The T construction uses the exists class degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassDegreeOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassDegreeOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_11.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOne
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_c5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_class_degree_one : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (τ : ι), 1 ≤ j → j < N → ∃ Q : Pol ι N, Q.IsHomogeneous (dimFl ι N - 1) ∧ degFl ι N (pLow j τ 1 * Q) = 1 := by sorry
