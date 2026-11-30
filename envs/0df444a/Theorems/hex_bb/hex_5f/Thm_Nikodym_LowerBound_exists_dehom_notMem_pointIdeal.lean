-- Prove2me | Theorems.hex_bb.hex_5f.Thm_Nikodym_LowerBound_exists_dehom_notMem_pointIdeal
-- name    : Nikodym.LowerBound.exists_dehom_notMem_pointIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:08:29.758643+00:00
-- url     : https://prove2.me/theorems/bb5f49da-7f7c-549c-993a-edae34f1b76b
-- title:
--   Lower Bound: exists dehom not Mem point Ideal
-- statement:
--   Node A08 (step 1): **the rational point.** For a nonzero form `c` in `k + 1` variables there
--   is `a : Fin k → K` with `c (1, a) ≠ 0`, i.e. `dehom c ∉ 𝔪ₐ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L228-L232
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L228-L232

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

theorem Nikodym.LowerBound.exists_dehom_notMem_pointIdeal [Infinite K] {γ : ℕ} {c : MvPolynomial (Fin (k + 1)) K}
    (hc : c.IsHomogeneous γ) (hc0 : c ≠ 0) : ∃ a : Fin k → K, dehom c ∉ pointIdeal a := by sorry
