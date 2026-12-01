-- Prove2me | Theorems.hex_9e.hex_5f.Thm_HodgeChi_b3_par_de_general
-- name    : HodgeChi.b3_par_de_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:39.713072+00:00
-- url     : https://prove2.me/theorems/9e5ff3d1-cc1c-54da-94be-fbb264f86001
-- title:
--   Hodge Chi: b3 par de general
-- statement:
--   Instancia n=3 (subsume chi3_par): b₃ = 4−χ_N(3,d) es par para todo d,
--       exactamente lo que hace falta para que h^{2,1} de una 3-fold esté bien
--       definido — ahora como corolario del teorema general, no un caso ad hoc.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L249-L251
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L249-L251

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.b3_par_de_general (d : Int) : (2 : Int) ∣ (4 - chiN 3 d) := by sorry
