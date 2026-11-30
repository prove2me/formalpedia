-- Prove2me | Theorems.hex_57.hex_3b.Thm_GlobalTheory_FlagPoly_degFl_pderiv_powerComb
-- name    : GlobalTheory.FlagPoly.degFl_pderiv_powerComb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:33.289532+00:00
-- url     : https://prove2.me/theorems/573b0a9c-9f3a-4240-bdf6-309fc13f069e
-- title:
--   Flag Poly: deg Fl pderiv power Comb
-- statement:
--   The Flag Poly construction uses the deg Fl pderiv power Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalDecomposition.lean#L25-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalDecomposition.lean#L25-L51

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

theorem GlobalTheory.FlagPoly.degFl_pderiv_powerComb {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (Q : ι → ℕ → Pol ι N) (τ : ι) (s : Finset (Fin N)) :
    degFl ι N (∑ i ∈ s, pderiv (τ, i) (∑ σ : ι, ∑ k ∈ Finset.Icc 1 N, pSum σ k * Q σ k)) =
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * degFl ι N ((∑ i ∈ s, X (τ, i) ^ (k - 1)) * Q τ k) := by sorry
