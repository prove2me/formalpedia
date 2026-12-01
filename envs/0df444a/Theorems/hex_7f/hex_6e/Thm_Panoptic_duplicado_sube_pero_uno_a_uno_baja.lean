-- Prove2me | Theorems.hex_7f.hex_6e.Thm_Panoptic_duplicado_sube_pero_uno_a_uno_baja
-- name    : Panoptic.duplicado_sube_pero_uno_a_uno_baja
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:03.668805+00:00
-- url     : https://prove2.me/theorems/7f6eebc3-eb8d-59b9-af22-34dd79f82c11
-- title:
--   Panoptic: duplicado sube pero uno a uno baja
-- statement:
--   La brecha entre las dos reglas, dicha de una vez: bajo acumulación de todos
--   los pares un duplicado suficientemente bueno sube la nota, mientras que bajo
--   emparejamiento uno a uno el mismo duplicado la baja. Una métrica que se puede
--   mover en direcciones opuestas según cómo se cuente no está midiendo calidad.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticDuplicados.lean#L91-L95
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticDuplicados.lean#L91-L95

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
set_option autoImplicit true
open Panoptic

theorem Panoptic.duplicado_sube_pero_uno_a_uno_baja
    (s v : ℝ) (n fp fn : ℕ) (hs : 0 < s) (hd : 0 < den n fp fn)
    (hv : pq s n fp fn < v) :
    pq s n fp fn < pq (s + v) (n + 1) fp fn ∧ pq s n (fp + 1) fn < pq s n fp fn := by sorry
