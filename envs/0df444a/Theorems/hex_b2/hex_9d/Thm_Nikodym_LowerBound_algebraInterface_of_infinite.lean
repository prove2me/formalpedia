-- Prove2me | Theorems.hex_b2.hex_9d.Thm_Nikodym_LowerBound_algebraInterface_of_infinite
-- name    : Nikodym.LowerBound.algebraInterface_of_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:33.629326+00:00
-- url     : https://prove2.me/theorems/b29dc554-11e9-4314-9466-b91425dd63f2
-- title:
--   Lower Bound: algebra Interface of infinite
-- statement:
--   Blueprint TR7: **the algebraic interface over an arbitrary field `K`**, assembled from the
--   input theorems A08 (`hA08`) and B03 (`hB03`) over the infinite field `RatFunc K` and from J02
--   (`choose_le_jetDim_of_infinite`). Every statement is transported along
--   `ι = MvPolynomial.map (algebraMap K (RatFunc K))`, using that `ι` preserves primality (TR4),
--   the Hilbert function, the degree (TR2), the quotient dimension (TR3), the jet dimension (TR6)
--   and minimal primes (TR5).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L119-L168
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L119-L168

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Theorems.hex_47.hex_1e.Thm_Nikodym_LowerBound_finite_minimalPrimes_sup

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))

theorem Nikodym.LowerBound.algebraInterface_of_infinite
    (hA08 : ∀ (I : Ideal (MvPolynomial (Fin d) (RatFunc K))), I.IsPrime → ∀ t : ℕ,
      hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I))
    (hB03 : ∀ (I : Ideal (MvPolynomial (Fin d) (RatFunc K))), I.IsPrime → 2 ≤ quotDim I →
      ∀ (g : MvPolynomial (Fin d) (RatFunc K)) (T : ℕ), g ∉ I → g.totalDegree ≤ T →
        I ⊔ Ideal.span {g} ≠ ⊤ →
        (∀ J ∈ (I ⊔ Ideal.span {g}).minimalPrimes, 0 < degree J) ∧
        ∑ J ∈ (finite_minimalPrimes_sup (RatFunc K) I g).toFinset, degree J ≤ T * degree I) :
    AlgebraInterface K d := by sorry
