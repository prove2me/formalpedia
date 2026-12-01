-- Prove2me | Theorems.hex_68.hex_3d.Thm_Panoptic_techo_dos_anotadores
-- name    : Panoptic.techo_dos_anotadores
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:19.9732+00:00
-- url     : https://prove2.me/theorems/683de7eb-4408-5146-9298-9832add2096f
-- title:
--   Panoptic: techo dos anotadores
-- statement:
--   **El techo del desacuerdo.**
--
--   Dos anotadores que marcan `a` y `b` instancias con `a < b`, y una predicción con
--   `m` instancias puntuada contra los dos. Como cada acierto contra el primero está
--   limitado por `a` y cada acierto contra el segundo por `m`, el numerador de PQ se
--   queda **estrictamente** por debajo del denominador: PQ < 1 es forzoso.
--
--   La holgura es `(b - a)/2`: exactamente la mitad del desacuerdo entre anotadores.
--   No hay predicción, ni modelo, que la salve.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L97-L103
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L97-L103

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho
set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]

theorem Panoptic.techo_dos_anotadores (m a b tpA tpB : ℕ)
    (hab : a < b) (hA : tpA ≤ a) (hB : tpB ≤ m) :
    ((tpA : ℝ) + tpB) < (m : ℝ) + ((a : ℝ) + b) / 2 := by sorry
