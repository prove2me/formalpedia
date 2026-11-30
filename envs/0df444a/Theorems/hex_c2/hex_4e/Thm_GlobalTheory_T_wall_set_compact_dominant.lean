-- Prove2me | Theorems.hex_c2.hex_4e.Thm_GlobalTheory_T_wall_set_compact_dominant
-- name    : GlobalTheory.T.wall_set_compact_dominant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:27:57.445098+00:00
-- url     : https://prove2.me/theorems/c24e58aa-af2a-4ffb-8766-04ba09b2955b
-- title:
--   T: wall set compact dominant
-- statement:
--   The T construction uses the wall set compact dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSetCompactDominantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSetCompactDominantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wall_set_compact_dominant : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (τ₀ : ι), 1 ≤ j → j < N → IsCompact (wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ)))) ∧ (∀ lam ∈ wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))), Dom lam) ∧ ∃ U : Set (ι → Fin N → ℝ), IsOpen U ∧ (∃ x ∈ U, GapZero j τ₀ x) ∧ ∀ x ∈ U, GapZero j τ₀ x → x ∈ wallSet j τ₀ (1 / (4 * (N : ℝ))) := by sorry
