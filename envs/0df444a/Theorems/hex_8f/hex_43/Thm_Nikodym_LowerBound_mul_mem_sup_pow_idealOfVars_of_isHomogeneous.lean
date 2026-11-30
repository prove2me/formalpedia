-- Prove2me | Theorems.hex_8f.hex_43.Thm_Nikodym_LowerBound_mul_mem_sup_pow_idealOfVars_of_isHomogeneous
-- name    : Nikodym.LowerBound.mul_mem_sup_pow_idealOfVars_of_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:14:15.581315+00:00
-- url     : https://prove2.me/theorems/8f4360da-2b30-41d3-907f-84b060970460
-- title:
--   Lower Bound: mul mem sup pow ideal Of Vars of is Homogeneous
-- statement:
--   Blueprint J01 (auxiliary): a form of degree `i` times an element of `I ⊔ 𝔪 ^ (j + 1)` lies
--   in `I ⊔ 𝔪 ^ (i + j + 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L59-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L59-L68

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

theorem Nikodym.LowerBound.mul_mem_sup_pow_idealOfVars_of_isHomogeneous {I : Ideal (MvPolynomial (Fin d) K)}
    {i j : ℕ} {a F : MvPolynomial (Fin d) K} (ha : a.IsHomogeneous i)
    (hF : F ∈ I ⊔ idealOfVars (Fin d) K ^ (j + 1)) :
    a * F ∈ I ⊔ idealOfVars (Fin d) K ^ (i + j + 1) := by sorry
