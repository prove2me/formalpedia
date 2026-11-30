-- Prove2me | Theorems.hex_78.hex_71.Thm_Nikodym_LowerBound_jetDim_bot
-- name    : Nikodym.LowerBound.jetDim_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:17:59.842744+00:00
-- url     : https://prove2.me/theorems/787116c1-3261-5c12-9eb5-756b7229ba3e
-- title:
--   Lower Bound: jet Dim bot
-- statement:
--   Blueprint F03: `j_{(0),x}(r) = (r - 1 + d).choose d` for `r ≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L335-L338
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L335-L338

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.jetDim_bot {r : ℕ} (hr : 1 ≤ r) :
    jetDim (⊥ : Ideal (MvPolynomial (Fin d) K)) x r = (r - 1 + d).choose d := by sorry
