-- Prove2me | Theorems.hex_5c.hex_f6.Thm_Nikodym_LowerBound_exists_eval_ne_zero
-- name    : Nikodym.LowerBound.exists_eval_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:06:43.859301+00:00
-- url     : https://prove2.me/theorems/5cf605ed-04df-5c50-9d14-7a30e3867aaa
-- title:
--   Lower Bound: exists eval ne zero
-- statement:
--   Node A08 (step 1): **a nonzero polynomial over an infinite field has a non-root.**
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L207-L213
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L207-L213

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

theorem Nikodym.LowerBound.exists_eval_ne_zero [Infinite K] {g : MvPolynomial (Fin k) K} (hg : g ≠ 0) :
    ∃ a : Fin k → K, eval a g ≠ 0 := by sorry
