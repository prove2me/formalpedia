-- Prove2me | Theorems.hex_bf.hex_20.Thm_Nikodym_LowerBound_one_le_totalDegree_of_sup_ne_top
-- name    : Nikodym.LowerBound.one_le_totalDegree_of_sup_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:17.979137+00:00
-- url     : https://prove2.me/theorems/bf20bbac-3281-4b30-af62-1cb9bedc515d
-- title:
--   Lower Bound: one le total Degree of sup ne top
-- statement:
--   Blueprint B03: a polynomial `g ∉ I` with `I + (g) ≠ P` has positive total degree (a nonzero
--   constant is a unit).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ProperCut.lean#L84-L97
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ProperCut.lean#L84-L97

import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Polynomial Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.one_le_totalDegree_of_sup_ne_top {I : Ideal (MvPolynomial (Fin d) K)}
    {g : MvPolynomial (Fin d) K} (hg : g ∉ I) (hne : I ⊔ Ideal.span {g} ≠ ⊤) :
    1 ≤ g.totalDegree := by sorry
