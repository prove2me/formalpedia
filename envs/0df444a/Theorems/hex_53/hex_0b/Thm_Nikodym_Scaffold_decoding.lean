-- Prove2me | Theorems.hex_53.hex_0b.Thm_Nikodym_Scaffold_decoding
-- name    : Nikodym.Scaffold.decoding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:56.677935+00:00
-- url     : https://prove2.me/theorems/530b1c53-912d-4552-9836-8982d9bd0ea6
-- title:
--   Scaffold: decoding
-- statement:
--   Blueprint D02: the decoding inequality. With `x = u + Q w` and `x' = u' + Q w'`, if
--   `trace (x ^ 2) = trace (x' ^ 2)` and `trace (w (x' - x)) = 0`, then
--   `|Q| ‖emb (w' - w)‖ ≤ ‖emb u‖ + ‖emb u'‖`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L41-L61
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L41-L61

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι] {σ : ι → R →+* ℝ}

theorem Nikodym.Scaffold.decoding (Q : ℤ) (u u' w w' : R)
    (hx : trace σ ((u + (Q : R) * w) ^ 2) = trace σ ((u' + (Q : R) * w') ^ 2))
    (hw : trace σ (w * ((u' + (Q : R) * w') - (u + (Q : R) * w))) = 0) :
    |Q| * ‖emb σ (w' - w)‖ ≤ ‖emb σ u‖ + ‖emb σ u'‖ := by sorry
