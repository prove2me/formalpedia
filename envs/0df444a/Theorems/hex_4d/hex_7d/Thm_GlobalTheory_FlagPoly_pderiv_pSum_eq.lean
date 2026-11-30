-- Prove2me | Theorems.hex_4d.hex_7d.Thm_GlobalTheory_FlagPoly_pderiv_pSum_eq
-- name    : GlobalTheory.FlagPoly.pderiv_pSum_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:20.602038+00:00
-- url     : https://prove2.me/theorems/4d7dd7b4-2445-43b5-b38a-770430f880ea
-- title:
--   Flag Poly: pderiv p Sum eq
-- statement:
--   The Flag Poly construction uses the pderiv p Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalDecomposition.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalDecomposition.lean#L10-L23

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_ac.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalDecomposition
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

theorem GlobalTheory.FlagPoly.pderiv_pSum_eq {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ σ : ι) (i : Fin N) (k : ℕ) :
    pderiv (τ, i) (pSum σ k : Pol ι N) =
      if σ = τ then C (k : ℝ) * X (τ, i) ^ (k - 1) else 0 := by sorry
