-- Prove2me | Theorems.hex_cd.hex_92.Thm_Panoptic_pq_fp_lt
-- name    : Panoptic.pq_fp_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:09.195721+00:00
-- url     : https://prove2.me/theorems/cd92dc6e-b2c3-5665-95e5-5551a84917d0
-- title:
--   Panoptic: pq fp lt
-- statement:
--   **Con emparejamiento uno a uno, el duplicado baja la nota.**
--
--   Si cada verdad sólo puede emparejarse una vez, el duplicado no empareja: cuenta
--   como falso positivo. El numerador no cambia y el denominador crece en ½, así que
--   el PQ baja estrictamente siempre que hubiera algo que perder (`0 < s`).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticDuplicados.lean#L79-L85
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticDuplicados.lean#L79-L85

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
set_option autoImplicit true
open Panoptic

theorem Panoptic.pq_fp_lt (s : ℝ) (n fp fn : ℕ) (hs : 0 < s) (hd : 0 < den n fp fn) :
    pq s n (fp + 1) fn < pq s n fp fn := by sorry
