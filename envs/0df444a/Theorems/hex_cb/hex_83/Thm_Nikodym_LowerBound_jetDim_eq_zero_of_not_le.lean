-- Prove2me | Theorems.hex_cb.hex_83.Thm_Nikodym_LowerBound_jetDim_eq_zero_of_not_le
-- name    : Nikodym.LowerBound.jetDim_eq_zero_of_not_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:02:39.869695+00:00
-- url     : https://prove2.me/theorems/cb83e5c5-df10-54af-bea3-f250b822b910
-- title:
--   Lower Bound: jet Dim eq zero of not le
-- statement:
--   Blueprint F03: if `I ⊄ 𝔪ₓ`, then `j_{I,x}(r) = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L366-L369
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L366-L369

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.jetDim_eq_zero_of_not_le {I : Ideal (MvPolynomial (Fin d) K)} {x : Fin d → K}
    (h : ¬ I ≤ pointIdeal x) (r : ℕ) : jetDim I x r = 0 := by sorry
