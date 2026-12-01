-- Prove2me | Theorems.hex_49.hex_19.Thm_PanopticFamilia_dup_iff
-- name    : PanopticFamilia.dup_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:18.193584+00:00
-- url     : https://prove2.me/theorems/4919f845-c8cf-57ac-a701-baf6960e9ab0
-- title:
--   Panoptic Familia: dup iff
-- statement:
--   **Duplicar sube la nota exactamente cuando el duplicado supera a la nota,
--   sean cuales sean los pesos.**
--
--   Añadir una predicción que empareja con una verdad ya emparejada suma `v` al
--   numerador y `1` al denominador, y no crea falsos positivos porque el evaluador
--   acumula todos los pares. Nótese que `a` y `b` no aparecen en la condición.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L72-L78
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticFamilia.lean#L72-L78

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
set_option autoImplicit true
open PanopticFamilia

theorem PanopticFamilia.dup_iff (a b s v : ℝ) (n fp fn : ℕ) (hd : 0 < den a b n fp fn) :
    m a b s n fp fn < m a b (s + v) (n + 1) fp fn ↔ m a b s n fp fn < v := by sorry
