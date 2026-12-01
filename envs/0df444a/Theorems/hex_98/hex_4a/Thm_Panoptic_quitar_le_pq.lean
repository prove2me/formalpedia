-- Prove2me | Theorems.hex_98.hex_4a.Thm_Panoptic_quitar_le_pq
-- name    : Panoptic.quitar_le_pq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:41.473493+00:00
-- url     : https://prove2.me/theorems/984af622-4206-5a13-8a55-c1b268e63f1e
-- title:
--   Panoptic: quitar le pq
-- statement:
--   Y el recíproco, que es el que decide en §93: si la aportación llega a `PQ/2`,
--   quitar la predicción **no** sube la nota.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L56-L60
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L56-L60

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
set_option autoImplicit true
open Panoptic

theorem Panoptic.quitar_le_pq (s p j : ℝ) (n fp fn : ℕ) (hd : 1 / 2 < den n fp fn)
    (h : pq s n fp fn / 2 ≤ p * j) : pqQuitar s p j n fp fn ≤ pq s n fp fn := by sorry
