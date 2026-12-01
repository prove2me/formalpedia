-- Prove2me | Theorems.hex_4c.hex_eb.Thm_Panoptic_quitar_candidato
-- name    : Panoptic.quitar_candidato
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:48.135074+00:00
-- url     : https://prove2.me/theorems/4ceb3cfd-aa1a-5cbb-81d9-c242d4cf4781
-- title:
--   Panoptic: quitar candidato
-- statement:
--   Añadir y quitar son inversos: quitar de la lista con el candidato añadido devuelve
--   el PQ de partida. Cierra el circuito `pq_candidato_iff` ↔ `pq_quitar_iff`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L64-L66
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L64-L66

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
set_option autoImplicit true
open Panoptic

theorem Panoptic.quitar_candidato (s p j : ℝ) (n fp fn : ℕ) :
    (s + p * j - p * j) / (den n fp fn + 1 / 2 - 1 / 2) = pq s n fp fn := by sorry
