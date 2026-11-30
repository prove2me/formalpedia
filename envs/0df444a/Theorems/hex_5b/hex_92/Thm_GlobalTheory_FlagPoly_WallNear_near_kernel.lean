-- Prove2me | Theorems.hex_5b.hex_92.Thm_GlobalTheory_FlagPoly_WallNear_near_kernel
-- name    : GlobalTheory.FlagPoly.WallNear.near_kernel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:09:31.202037+00:00
-- url     : https://prove2.me/theorems/5b924840-f9da-4dd1-9047-84fb3172e965
-- title:
--   Wall Near: near kernel
-- statement:
--   The Wall Near construction uses the near kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean#L35-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean#L35-L59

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

theorem GlobalTheory.FlagPoly.WallNear.near_kernel {V S M : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Finite M]
    (φ : S → V →ₗ[ℝ] ℝ) (ψ : M → V →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : V) (e : ℝ), 0 ≤ e → (∀ s, |φ s v| ≤ e) →
      ∃ u : V, (∀ s, φ s u = 0) ∧ ∀ m, |ψ m (v - u)| ≤ C * e := by sorry
