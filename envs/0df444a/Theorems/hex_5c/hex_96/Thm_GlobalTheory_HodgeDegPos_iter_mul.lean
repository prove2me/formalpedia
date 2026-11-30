-- Prove2me | Theorems.hex_5c.hex_96.Thm_GlobalTheory_HodgeDegPos_iter_mul
-- name    : GlobalTheory.HodgeDegPos.iter_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:15.74308+00:00
-- url     : https://prove2.me/theorems/5c960b10-6516-412d-9a48-28274fec7fb8
-- title:
--   Hodge Deg Pos: iter mul
-- statement:
--   The Hodge Deg Pos construction uses the iter mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L91-L99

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
variable {A : Type} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A)

theorem GlobalTheory.HodgeDegPos.iter_mul (l F : A) (c : ℝ) (hl : D l = algebraMap ℝ A c) (n : ℕ) :
    D^[n + 1] (l * F) = l * D^[n + 1] F + (((n : ℝ) + 1) * c) • D^[n] F := by sorry
