-- Prove2me | Theorems.hex_4d.hex_d2.Thm_GlobalTheory_HodgeDegPos_coeff_sameP
-- name    : GlobalTheory.HodgeDegPos.coeff_sameP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:36:11.923829+00:00
-- url     : https://prove2.me/theorems/4dd2bf09-0a4a-4945-8a4a-fcf8db0c1d92
-- title:
--   Hodge Deg Pos: coeff same P
-- statement:
--   The Hodge Deg Pos construction uses the coeff same P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L277-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L277-L290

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

theorem GlobalTheory.HodgeDegPos.coeff_sameP (j : ℕ) (hj : j ≤ N) :
    (∏ p ∈ sameP ι N j, rootP p).coeff (Finsupp.equivFunOnFinite.symm (fibExp ι N j)) = 1 := by sorry
