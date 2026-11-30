-- Prove2me | Theorems.hex_b9.hex_3b.Thm_GlobalTheory_FlagPoly_WallNear_bound_of_mem_span
-- name    : GlobalTheory.FlagPoly.WallNear.bound_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:31.073805+00:00
-- url     : https://prove2.me/theorems/b93b8f5b-0330-4d46-8760-88c55d9dc924
-- title:
--   Wall Near: bound of mem span
-- statement:
--   The Wall Near construction uses the bound of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean#L12-L33

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallNear

theorem GlobalTheory.FlagPoly.WallNear.bound_of_mem_span {V S : Type*} [AddCommGroup V] [Module ℝ V] (φ : S → V →ₗ[ℝ] ℝ)
    (f : V →ₗ[ℝ] ℝ) (hf : f ∈ Submodule.span ℝ (Set.range φ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : V) (e : ℝ), 0 ≤ e → (∀ s, |φ s v| ≤ e) → |f v| ≤ C * e := by sorry
