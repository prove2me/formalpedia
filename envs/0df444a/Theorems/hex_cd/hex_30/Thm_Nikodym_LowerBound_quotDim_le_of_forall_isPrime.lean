-- Prove2me | Theorems.hex_cd.hex_30.Thm_Nikodym_LowerBound_quotDim_le_of_forall_isPrime
-- name    : Nikodym.LowerBound.quotDim_le_of_forall_isPrime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:31:02.929581+00:00
-- url     : https://prove2.me/theorems/cd30ed47-98ac-5126-846a-ab789c45c187
-- title:
--   Lower Bound: quot Dim le of forall is Prime
-- statement:
--   Blueprint D01: **`quotDim` is controlled by the primes over `J`.** For a proper ideal `J` of
--   `MvPolynomial (Fin d) K`, if `quotDim p ≤ n` for every prime `p ⊇ J`, then `quotDim J ≤ n`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/DimensionExtra.lean#L61-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/DimensionExtra.lean#L61-L68

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.quotDim_le_of_forall_isPrime {J : Ideal (MvPolynomial (Fin d) K)} {n : ℕ}
    (h : ∀ p : Ideal (MvPolynomial (Fin d) K), p.IsPrime → J ≤ p → quotDim p ≤ n) (hJ : J ≠ ⊤) :
    quotDim J ≤ n := by sorry
