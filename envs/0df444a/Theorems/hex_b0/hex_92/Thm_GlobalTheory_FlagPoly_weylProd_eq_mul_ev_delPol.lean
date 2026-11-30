-- Prove2me | Theorems.hex_b0.hex_92.Thm_GlobalTheory_FlagPoly_weylProd_eq_mul_ev_delPol
-- name    : GlobalTheory.FlagPoly.weylProd_eq_mul_ev_delPol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:53:16.4823+00:00
-- url     : https://prove2.me/theorems/b092b2ff-d6a2-5fcc-b19a-9d5c9eb339cf
-- title:
--   Flag Poly: weyl Prod eq mul ev del Pol
-- statement:
--   The Flag Poly construction uses the weyl Prod eq mul ev del Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqDiscriminantMultiple.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqDiscriminantMultiple.lean#L10-L20

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_29.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormulaStatement
import Definitions.hex_f1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultiple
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

theorem GlobalTheory.FlagPoly.weylProd_eq_mul_ev_delPol {ι : Type} [Fintype ι] {N : ℕ} (lam : ι → Fin N → ℝ) :
    Formalism.DegreeFormula.weylProd lam =
      (∏ _τ : ι, ∏ i : Fin N, ∏ k : Fin N, if i < k then ((k : ℝ) - (i : ℝ))⁻¹ else 1) *
        GlobalTheory.FlagPoly.ev lam (delPol ι N) := by sorry
