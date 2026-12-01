-- Prove2me | Theorems.hex_d2.hex_55.Thm_PanopticFamilia_fp_baja
-- name    : PanopticFamilia.fp_baja
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:10.387771+00:00
-- url     : https://prove2.me/theorems/d255268b-cf4a-508a-b8bf-2f34f5033b99
-- title:
--   Panoptic Familia: fp baja
-- statement:
--   **Con emparejamiento uno a uno el duplicado baja la nota, si `a > 0`.**
--
--   Al no poder emparejar (su verdad ya está tomada) cuenta como falso positivo: el
--   numerador no cambia y el denominador crece en `a`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L101-L106
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L101-L106

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
set_option autoImplicit true
open PanopticFamilia

theorem PanopticFamilia.fp_baja (a b s : ℝ) (n fp fn : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hd : 0 < den a b n fp fn) :
    m a b s n (fp + 1) fn < m a b s n fp fn := by sorry
