-- Prove2me | Theorems.hex_d8.hex_70.Thm_GlobalTheory_HodgeDegPos_card_fin_filter
-- name    : GlobalTheory.HodgeDegPos.card_fin_filter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:19:50.649199+00:00
-- url     : https://prove2.me/theorems/d8703fb5-5b19-41d1-ad54-968da8338242
-- title:
--   Hodge Deg Pos: card fin filter
-- statement:
--   The Hodge Deg Pos construction uses the card fin filter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L218-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L218-L226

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

theorem GlobalTheory.HodgeDegPos.card_fin_filter (q : ℕ → Prop) [DecidablePred q] (a b : ℕ) (hb : b ≤ N) (h : ∀ i < N, q i ↔ a ≤ i ∧ i < b) :
    (Finset.univ.filter fun i : Fin N => q i).card = b - a := by sorry
