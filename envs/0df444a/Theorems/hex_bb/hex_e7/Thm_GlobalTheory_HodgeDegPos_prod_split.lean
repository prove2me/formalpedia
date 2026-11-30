-- Prove2me | Theorems.hex_bb.hex_e7.Thm_GlobalTheory_HodgeDegPos_prod_split
-- name    : GlobalTheory.HodgeDegPos.prod_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:11.840571+00:00
-- url     : https://prove2.me/theorems/bbe7b4b0-bd9d-548e-a352-62393eaccc6b
-- title:
--   Hodge Deg Pos: prod split
-- statement:
--   The Hodge Deg Pos construction uses the prod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L238-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L238-L246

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

theorem GlobalTheory.HodgeDegPos.prod_split (j : ℕ) :
    ∏ p ∈ Finset.univ.filter (fun p : ι × Fin N × Fin N => p.2.1 < p.2.2), rootP p =
      (∏ p ∈ crossP ι N j, rootP p) * ∏ p ∈ sameP ι N j, rootP p := by sorry
