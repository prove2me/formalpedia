-- Prove2me | Theorems.hex_9b.hex_ab.Thm_Nikodym_LowerBound_totalDegree_dehom_le
-- name    : Nikodym.LowerBound.totalDegree_dehom_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:07:52.757199+00:00
-- url     : https://prove2.me/theorems/9babdab2-ee60-4aba-87f6-6fb15aa12ed7
-- title:
--   Lower Bound: total Degree dehom le
-- statement:
--   Node A08 (step 5): the dehomogenization of a form of degree `m` has total degree `≤ m`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L222-L224
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L222-L224

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}

theorem Nikodym.LowerBound.totalDegree_dehom_le {m : ℕ} {s : MvPolynomial (Fin (k + 1)) K}
    (hs : s.IsHomogeneous m) : (dehom s).totalDegree ≤ m := by sorry
