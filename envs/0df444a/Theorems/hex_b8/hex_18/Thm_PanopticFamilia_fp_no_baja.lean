-- Prove2me | Theorems.hex_b8.hex_18.Thm_PanopticFamilia_fp_no_baja
-- name    : PanopticFamilia.fp_no_baja
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:22.503784+00:00
-- url     : https://prove2.me/theorems/b818cd59-2a61-5b39-bf22-88206c203e41
-- title:
--   Panoptic Familia: fp no baja
-- statement:
--   **La frontera exacta.** Si los falsos positivos no pesan (`a = 0`), ni
--   siquiera el emparejamiento uno a uno castiga al duplicado: la nota se queda
--   igual. Es decir, `a > 0` en el teorema anterior no es una comodidad técnica,
--   es la hipótesis justa.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L112-L114
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L112-L114

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
set_option autoImplicit true
open PanopticFamilia

theorem PanopticFamilia.fp_no_baja (b s : ℝ) (n fp fn : ℕ) :
    m 0 b s n (fp + 1) fn = m 0 b s n fp fn := by sorry
