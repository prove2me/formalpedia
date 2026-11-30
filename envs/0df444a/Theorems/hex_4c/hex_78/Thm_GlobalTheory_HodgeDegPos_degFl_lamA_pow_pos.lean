-- Prove2me | Theorems.hex_4c.hex_78.Thm_GlobalTheory_HodgeDegPos_degFl_lamA_pow_pos
-- name    : GlobalTheory.HodgeDegPos.degFl_lamA_pow_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:13:41.169098+00:00
-- url     : https://prove2.me/theorems/4c78a7ee-82bc-5167-9202-4e64811d5baa
-- title:
--   Hodge Deg Pos: deg Fl lam A pow pos
-- statement:
--   The Hodge Deg Pos construction uses the deg Fl lam A pow pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L337-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L337-L343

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

theorem GlobalTheory.HodgeDegPos.degFl_lamA_pow_pos : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) [Nonempty ι] (j : ℕ), 1 ≤ j → j < N →
    0 < degFl ι N (lamA ι N j ^ dimGr ι N j * fibPt ι N j) := by sorry
