-- Prove2me | Theorems.hex_a5.hex_15.Thm_HodgeChi_chiN_par
-- name    : HodgeChi.chiN_par
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:59.948206+00:00
-- url     : https://prove2.me/theorems/a515fd06-40d9-5d55-8929-bdae03431ab1
-- title:
--   Hodge Chi: chi N par
-- statement:
--   EL TEOREMA GENERAL: para TODO n impar y TODO entero d, χ_N(n,d) es par.
--       Generaliza `chi3_par` (solo n=3) a TODA dimensión impar.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L241-L244
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L241-L244

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.chiN_par (n : ℕ) (himpar : Odd n) (d : Int) : (2 : Int) ∣ chiN n d := by sorry
