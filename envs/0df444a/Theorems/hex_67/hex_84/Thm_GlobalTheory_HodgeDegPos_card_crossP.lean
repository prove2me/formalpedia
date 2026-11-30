-- Prove2me | Theorems.hex_67.hex_84.Thm_GlobalTheory_HodgeDegPos_card_crossP
-- name    : GlobalTheory.HodgeDegPos.card_crossP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:36:24.121853+00:00
-- url     : https://prove2.me/theorems/67846cef-d5f1-4ac6-a7d7-76a1768ec59c
-- title:
--   Hodge Deg Pos: card cross P
-- statement:
--   The Hodge Deg Pos construction uses the card cross P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L229-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L229-L235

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]

theorem GlobalTheory.HodgeDegPos.card_crossP (j : ℕ) (hj : j ≤ N) : (crossP ι N j).card = dimGr ι N j := by sorry
