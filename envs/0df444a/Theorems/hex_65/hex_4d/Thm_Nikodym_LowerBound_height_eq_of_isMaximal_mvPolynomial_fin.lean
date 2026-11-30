-- Prove2me | Theorems.hex_65.hex_4d.Thm_Nikodym_LowerBound_height_eq_of_isMaximal_mvPolynomial_fin
-- name    : Nikodym.LowerBound.height_eq_of_isMaximal_mvPolynomial_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:02:33.267269+00:00
-- url     : https://prove2.me/theorems/654da58c-b2fb-44ba-9123-90d765cf392a
-- title:
--   Lower Bound: height eq of is Maximal mv Polynomial fin
-- statement:
--   Blueprint A01 (3): **maximal ideals of a polynomial ring over a field have full height.**
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L117-L137
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L117-L137

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K]

theorem Nikodym.LowerBound.height_eq_of_isMaximal_mvPolynomial_fin :
    ∀ (s : ℕ) (𝔫 : Ideal (MvPolynomial (Fin s) K)), 𝔫.IsMaximal → 𝔫.height = s
  := by sorry
