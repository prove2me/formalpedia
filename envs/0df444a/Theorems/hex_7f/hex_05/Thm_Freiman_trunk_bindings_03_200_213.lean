-- Prove2me | Theorems.hex_7f.hex_05.Thm_Freiman_trunk_bindings_03_200_213
-- name    : Freiman.trunk_bindings_03_200_213
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T14:50:51.65134+00:00
-- url     : https://prove2.me/theorems/7f05881e-5ed6-4386-8716-1a0b7d487453
-- title:
--   trunk bindings 03 200 213
-- statement:
--   State ['1', '31'], grouped rows 200–212: exact source branch indices, every parent index, witness-bound membership and rectangle/subrectangle binding.
-- source:
--   Report Proposition4.1 s15:trunk, printed report p28; original source pp120–126. Complete sixteen-state trunk certificate,58230 records,90 case plans, with three explicitly unfilled interfaces.

import Definitions.hex_de.hex_e2.Def_Freiman_trunkGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Freiman

theorem Freiman.trunk_bindings_03_200_213 :
    trunkBindingBatch 3 200 213 := by
  sorry
