-- Prove2me | Theorems.hex_97.hex_a4.Thm_Nikodym_LowerBound_sup_pointIdeal_eq_top_of_not_le
-- name    : Nikodym.LowerBound.sup_pointIdeal_eq_top_of_not_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:18:05.003844+00:00
-- url     : https://prove2.me/theorems/97a492e1-2399-5a31-b44a-26d032729bb7
-- title:
--   Lower Bound: sup point Ideal eq top of not le
-- statement:
--   Blueprint F03: if `I ⊄ 𝔪ₓ`, then `I + 𝔪ₓ = P_d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L348-L353
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L348-L353

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.sup_pointIdeal_eq_top_of_not_le {I : Ideal (MvPolynomial (Fin d) K)} {x : Fin d → K}
    (h : ¬ I ≤ pointIdeal x) : I ⊔ pointIdeal x = ⊤ := by sorry
