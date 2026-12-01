-- Prove2me | Theorems.hex_93.hex_ed.Thm_HodgeChi_chi3_par
-- name    : HodgeChi.chi3_par
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:00.067159+00:00
-- url     : https://prove2.me/theorems/93ed211e-0bab-5345-88c1-e4cc64f9dd7b
-- title:
--   Hodge Chi: chi3 par
-- statement:
--   χ(d) es PAR para TODO entero d — no una instancia, el hecho general que hace
--       que h^{2,1} = (4−χ)/2 − h^{3,0} sea siempre un entero.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L146-L149
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L146-L149

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.chi3_par (d : Int) : Even (chi3 d) := by sorry
