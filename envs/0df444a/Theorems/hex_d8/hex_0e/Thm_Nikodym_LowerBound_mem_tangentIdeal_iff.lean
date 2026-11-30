-- Prove2me | Theorems.hex_d8.hex_0e.Thm_Nikodym_LowerBound_mem_tangentIdeal_iff
-- name    : Nikodym.LowerBound.mem_tangentIdeal_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:45:26.072678+00:00
-- url     : https://prove2.me/theorems/d80e45b9-53af-5475-b867-10def76bbea4
-- title:
--   Lower Bound: mem tangent Ideal iff
-- statement:
--   Blueprint J01: a form of degree `n` lies in the tangent-cone ideal iff it lies in
--   `I ⊔ 𝔪 ^ (n + 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L135-L139
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L135-L139

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)

theorem Nikodym.LowerBound.mem_tangentIdeal_iff {n : ℕ} {F : MvPolynomial (Fin d) K} (hF : F.IsHomogeneous n) :
    F ∈ tangentIdeal I ↔ F ∈ I ⊔ idealOfVars (Fin d) K ^ (n + 1) := by sorry
