-- Prove2me | Theorems.hex_75.hex_69.Thm_Nikodym_LowerBound_mk_aeval
-- name    : Nikodym.LowerBound.mk_aeval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:40.382943+00:00
-- url     : https://prove2.me/theorems/7569521c-ef8a-56ed-bbb6-3cf70729aff4
-- title:
--   Lower Bound: mk aeval
-- statement:
--   Blueprint J02 (auxiliary): the class in `P ⧸ J` of `aeval y G` is `aeval (mk J ∘ y) G`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L51-L55
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L51-L55

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}

theorem Nikodym.LowerBound.mk_aeval (J : Ideal (MvPolynomial (Fin d) K)) (y : Fin s → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin s) K) :
    Ideal.Quotient.mk J (aeval y G) = aeval (fun i ↦ Ideal.Quotient.mk J (y i)) G := by sorry
