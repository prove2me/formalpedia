-- Prove2me | Theorems.hex_b2.hex_92.Thm_Panoptic_pq_quitar_iff
-- name    : Panoptic.pq_quitar_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:25.538435+00:00
-- url     : https://prove2.me/theorems/b292de9e-d7ca-51ce-9530-1fb657a81740
-- title:
--   Panoptic: pq quitar iff
-- statement:
--   **Quitar sube el PQ si y solo si la aportación es menor que PQ/2.** Se pide que el
--   denominador restante sea positivo (queda al menos otra predicción o anotación).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L38-L47
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L38-L47

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
set_option autoImplicit true
open Panoptic

theorem Panoptic.pq_quitar_iff (s p j : ℝ) (n fp fn : ℕ) (hd : 1 / 2 < den n fp fn) :
    pq s n fp fn < pqQuitar s p j n fp fn ↔ p * j < pq s n fp fn / 2 := by sorry
