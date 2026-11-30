-- Prove2me | Theorems.hex_7b.hex_c9.Thm_UpperTheory_graded_matrix_mul_inv
-- name    : UpperTheory.graded_matrix_mul_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:22.453453+00:00
-- url     : https://prove2.me/theorems/7bc96059-f788-505c-bc10-f834c17eb43b
-- title:
--   Upper Theory: graded matrix mul inv
-- statement:
--   The Upper Theory construction uses the graded matrix mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/GradedMatrixMulInv.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/GradedMatrixMulInv.lean#L66-L74

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_65.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GradedMatrixMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.graded_matrix_mul_inv :
    ∀ {O R : Type} [CommRing O] [CommRing R] [Algebra O R] [Finite R] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜] (x y : GG 3 R), GrMat 𝒜 x.mat → GrMat 𝒜 y.mat → GrMat 𝒜 (x * y).mat ∧ GrMat 𝒜 (x⁻¹).mat := by sorry
