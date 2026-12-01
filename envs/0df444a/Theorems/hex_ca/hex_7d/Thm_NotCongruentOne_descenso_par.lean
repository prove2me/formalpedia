-- Prove2me | Theorems.hex_ca.hex_7d.Thm_NotCongruentOne_descenso_par
-- name    : NotCongruentOne.descenso_par
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:36.84888+00:00
-- url     : https://prove2.me/theorems/ca7d2861-8838-5185-8c1e-49b886df76aa
-- title:
--   Not Congruent One: descenso par
-- statement:
--   The descent in the case `y` even: from `x² = o² + e²` and `y² = 2·o·e` (o odd, e even,
--   coprime, all positive) a solution with smaller `|x|`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L91-L150
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L91-L150

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
set_option autoImplicit true
open NotCongruentOne

theorem NotCongruentOne.descenso_par {o e x y : ℤ} (ho : 0 < o) (he : 0 < e) (hx : 0 < x) (ho2 : o % 2 = 1)
    (he2 : e % 2 = 0) (hoe : Int.gcd o e = 1) (hxoe : x ^ 2 = o ^ 2 + e ^ 2)
    (hy : y ^ 2 = 2 * o * e) :
    ∃ u v q, Sol u v q ∧ u.natAbs < x.natAbs := by sorry
