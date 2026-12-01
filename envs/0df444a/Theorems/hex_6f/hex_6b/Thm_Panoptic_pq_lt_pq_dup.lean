-- Prove2me | Theorems.hex_6f.hex_6b.Thm_Panoptic_pq_lt_pq_dup
-- name    : Panoptic.pq_lt_pq_dup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:01.037021+00:00
-- url     : https://prove2.me/theorems/6f6b1dd3-1aeb-5856-8c49-d27099819266
-- title:
--   Panoptic: pq lt pq dup
-- statement:
--   La misma cuenta, en la forma en que se usa: si el duplicado es mejor que el
--   PQ actual, la nota sube **estrictamente**.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticDuplicados.lean#L70-L72
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticDuplicados.lean#L70-L72

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
set_option autoImplicit true
open Panoptic

theorem Panoptic.pq_lt_pq_dup (s v : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn)
    (hv : pq s n fp fn < v) : pq s n fp fn < pq (s + v) (n + 1) fp fn := by sorry
