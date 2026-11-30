-- Prove2me | Theorems.hex_91.hex_63.Thm_Nikodym_LowerBound_quotDim_add_one_of_mem_minimalPrimes_sup
-- name    : Nikodym.LowerBound.quotDim_add_one_of_mem_minimalPrimes_sup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:11:02.912721+00:00
-- url     : https://prove2.me/theorems/9163e1c0-a5e9-561f-8800-87d4b29ab582
-- title:
--   Lower Bound: quot Dim add one of mem minimal Primes sup
-- statement:
--   Blueprint A01 (6) in terms of `quotDim`: a minimal prime `J` over `I + (g)`, for `I` prime and
--   `g ∉ I`, has `quotDim J + 1 = quotDim I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/DimensionExtra.lean#L72-L77
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/DimensionExtra.lean#L72-L77

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.quotDim_add_one_of_mem_minimalPrimes_sup {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    {g : MvPolynomial (Fin d) K} (hg : g ∉ I) {J : Ideal (MvPolynomial (Fin d) K)}
    (hJ : J ∈ (I ⊔ Ideal.span {g}).minimalPrimes) : quotDim J + 1 = quotDim I := by sorry
