-- Prove2me | Theorems.hex_97.hex_9b.Thm_Nikodym_LowerBound_jetIdeal_eq_top_of_not_le
-- name    : Nikodym.LowerBound.jetIdeal_eq_top_of_not_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:18:06.624779+00:00
-- url     : https://prove2.me/theorems/979bdb9b-d1d9-5d68-a988-71b117b22d78
-- title:
--   Lower Bound: jet Ideal eq top of not le
-- statement:
--   Blueprint F03: if `I ⊄ 𝔪ₓ`, then `I + 𝔪ₓ ^ r = P_d` for every `r`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L356-L358
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L356-L358

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.jetIdeal_eq_top_of_not_le {I : Ideal (MvPolynomial (Fin d) K)} {x : Fin d → K}
    (h : ¬ I ≤ pointIdeal x) (r : ℕ) : jetIdeal I x r = ⊤ := by sorry
