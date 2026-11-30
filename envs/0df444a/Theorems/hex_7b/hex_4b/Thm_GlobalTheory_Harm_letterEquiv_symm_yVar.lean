-- Prove2me | Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
-- name    : GlobalTheory.Harm.letterEquiv_symm_yVar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:42:28.45678+00:00
-- url     : https://prove2.me/theorems/7b4b779d-e136-5d5d-89d4-f60c77c53a6b
-- title:
--   Harm: letter Equiv symm y Var
-- statement:
--   The Harm construction uses the letter Equiv symm y Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoordLetterEquivApplyConjugate.lean#L232-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoordLetterEquivApplyConjugate.lean#L232-L234

import Mathlib
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjEmbRt
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (H : Tor.Host E)
variable {H} (D : Tor.Datum H)
variable (n : ℕ)
variable {D n}

theorem GlobalTheory.Harm.letterEquiv_symm_yVar (t : HostType H) (b : Fin D.q) (k : Fin n) :
    (letterEquiv D n).symm (yVar t b k) =
      Tor.letter (Tor.conjEmb t.1) b k (b.isLt.trans_eq (mult_conjEmb_of_mem D t.2).symm) := by sorry

attribute [defeq] GlobalTheory.Harm.letterEquiv_symm_yVar
