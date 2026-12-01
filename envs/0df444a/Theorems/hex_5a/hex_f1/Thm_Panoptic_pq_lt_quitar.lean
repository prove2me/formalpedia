-- Prove2me | Theorems.hex_5a.hex_f1.Thm_Panoptic_pq_lt_quitar
-- name    : Panoptic.pq_lt_quitar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:40.918647+00:00
-- url     : https://prove2.me/theorems/5af10acd-7a56-5b5c-b5af-9f5de5d44a75
-- title:
--   Panoptic: pq lt quitar
-- statement:
--   La forma en que se usa: por debajo del umbral, quitar **sube** la nota.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L50-L52
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L50-L52

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
set_option autoImplicit true
open Panoptic

theorem Panoptic.pq_lt_quitar (s p j : ℝ) (n fp fn : ℕ) (hd : 1 / 2 < den n fp fn)
    (h : p * j < pq s n fp fn / 2) : pq s n fp fn < pqQuitar s p j n fp fn := by sorry
