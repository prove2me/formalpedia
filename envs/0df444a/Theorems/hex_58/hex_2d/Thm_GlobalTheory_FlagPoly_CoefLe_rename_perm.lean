-- Prove2me | Theorems.hex_58.hex_2d.Thm_GlobalTheory_FlagPoly_CoefLe_rename_perm
-- name    : GlobalTheory.FlagPoly.CoefLe.rename_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:15:06.100546+00:00
-- url     : https://prove2.me/theorems/582dbcbe-9c00-5477-a6b3-28a7453894d9
-- title:
--   Coef Le: rename perm
-- statement:
--   The Coef Le construction uses the rename perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqualCoeffsOfSymmetric.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqualCoeffsOfSymmetric.lean#L19-L29

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly

theorem GlobalTheory.FlagPoly.CoefLe.rename_perm {ι : Type} {N : ℕ} (σ : ι ≃ ι) {P : Pol ι N} {e : ℝ} (h : CoefLe P e) :
    CoefLe (rename (fun x : ι × Fin N => (σ x.1, x.2)) P) e := by sorry
