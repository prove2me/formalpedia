-- Prove2me | Theorems.hex_80.hex_05.Thm_HodgeChi_h21_quintica_de_formula_general
-- name    : HodgeChi.h21_quintica_de_formula_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:36.547095+00:00
-- url     : https://prove2.me/theorems/80058d29-b736-55bb-b69a-9d82180e8d9a
-- title:
--   Hodge Chi: h21 quintica de formula general
-- statement:
--   h^{2,1}(d) = (4−χ(d))/2 − h^{3,0}(d), bien definido (entero) para todo d, con
--       h^{3,0} = C(d−1,4) (m=d−1 como Nat, aquí ya como valor concreto por caso). La
--       quíntica (d=5, m=4): (4−(−200))/2 − 1 = 102 − 1 = 101 — el 101 clásico de la
--       simetría especular (Candelas, de la Ossa, Green y Parkes, Nucl. Phys. B 359
--       (1991) 21–74, doi:10.1016/0550-3213(91)90292-6).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L161-L163
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L161-L163

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.h21_quintica_de_formula_general :
    (4 - chi3 5) / 2 - (pg 4 3 : Int) = 101 := by sorry
