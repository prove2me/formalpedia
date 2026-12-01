-- Prove2me | Theorems.hex_d5.hex_63.Thm_Panoptic_pq_lt_candidato
-- name    : Panoptic.pq_lt_candidato
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:10.82961+00:00
-- url     : https://prove2.me/theorems/d563ad83-956b-5da0-a2fd-3a315bf40b6d
-- title:
--   Panoptic: pq lt candidato
-- statement:
--   La forma en que se usa al decidir: si el candidato supera el umbral, entra.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticCandidato.lean#L67-L69
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticCandidato.lean#L67-L69

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_02.hex_2b.Def_PanopticCandidato
set_option autoImplicit true
open Panoptic

theorem Panoptic.pq_lt_candidato (s p j : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn)
    (h : pq s n fp fn / 2 < p * j) : pq s n fp fn < pqCandidato s p j n fp fn := by sorry
