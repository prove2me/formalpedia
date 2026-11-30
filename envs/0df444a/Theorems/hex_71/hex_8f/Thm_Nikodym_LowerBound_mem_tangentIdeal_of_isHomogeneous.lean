-- Prove2me | Theorems.hex_71.hex_8f.Thm_Nikodym_LowerBound_mem_tangentIdeal_of_isHomogeneous
-- name    : Nikodym.LowerBound.mem_tangentIdeal_of_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:33.703026+00:00
-- url     : https://prove2.me/theorems/718f6c99-d724-510c-9168-05293c534951
-- title:
--   Lower Bound: mem tangent Ideal of is Homogeneous
-- statement:
--   Blueprint J01: a form of degree `n` lying in `I ⊔ 𝔪 ^ (n + 1)` lies in the tangent-cone
--   ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L94-L97
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L94-L97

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

theorem Nikodym.LowerBound.mem_tangentIdeal_of_isHomogeneous {n : ℕ} {F : MvPolynomial (Fin d) K}
    (hF : F.IsHomogeneous n) (h : F ∈ I ⊔ idealOfVars (Fin d) K ^ (n + 1)) :
    F ∈ tangentIdeal I := by sorry
