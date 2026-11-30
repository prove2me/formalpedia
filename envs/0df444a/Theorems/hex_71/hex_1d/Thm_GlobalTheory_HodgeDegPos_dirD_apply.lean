-- Prove2me | Theorems.hex_71.hex_1d.Thm_GlobalTheory_HodgeDegPos_dirD_apply
-- name    : GlobalTheory.HodgeDegPos.dirD_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:21:32.799874+00:00
-- url     : https://prove2.me/theorems/711d9111-4728-4c52-9040-134e5378d6ff
-- title:
--   Hodge Deg Pos: dir D apply
-- statement:
--   The Hodge Deg Pos construction uses the dir D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L68-L72

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {S : Type} [Fintype S] [DecidableEq S]

theorem GlobalTheory.HodgeDegPos.dirD_apply (c : S → ℝ) (Q : MvPolynomial S ℝ) : dirD c Q = ∑ s, c s • pderiv s Q := by sorry
