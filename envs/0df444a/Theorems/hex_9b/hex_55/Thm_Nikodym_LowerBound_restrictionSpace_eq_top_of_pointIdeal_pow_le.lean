-- Prove2me | Theorems.hex_9b.hex_55.Thm_Nikodym_LowerBound_restrictionSpace_eq_top_of_pointIdeal_pow_le
-- name    : Nikodym.LowerBound.restrictionSpace_eq_top_of_pointIdeal_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:38.360631+00:00
-- url     : https://prove2.me/theorems/9b5513cb-fd57-50c5-b2e7-1fc3332f1fd6
-- title:
--   Lower Bound: restriction Space eq top of point Ideal pow le
-- statement:
--   Blueprint TR6: if `𝔪ₓ ^ r ≤ J`, then `P ⧸ J` is spanned by the classes of the polynomials of
--   total degree at most `r - 1`, i.e. `V_J(r - 1) = ⊤`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L378-L398
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L378-L398

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')

theorem Nikodym.LowerBound.restrictionSpace_eq_top_of_pointIdeal_pow_le {J : Ideal (MvPolynomial (Fin d) K)}
    {x : Fin d → K} {r : ℕ} (hJ : pointIdeal x ^ r ≤ J) :
    restrictionSpace J (r - 1) = ⊤ := by sorry
