-- Prove2me | Theorems.hex_5b.hex_54.Thm_GlobalTheory_HodgeDegPos_degFl_eq_apol
-- name    : GlobalTheory.HodgeDegPos.degFl_eq_apol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:36:25.688291+00:00
-- url     : https://prove2.me/theorems/5b542a0a-90b1-4600-90d8-e3fc316b531d
-- title:
--   Hodge Deg Pos: deg Fl eq apol
-- statement:
--   The Hodge Deg Pos construction uses the deg Fl eq apol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L189-L197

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

theorem GlobalTheory.HodgeDegPos.degFl_eq_apol (P : Pol ι N) :
    facM (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))) * degFl ι N P = (-1) ^ dimFl ι N *
      apol P (∏ p ∈ Finset.univ.filter (fun p : ι × Fin N × Fin N => p.2.1 < p.2.2), rootP p) := by sorry
