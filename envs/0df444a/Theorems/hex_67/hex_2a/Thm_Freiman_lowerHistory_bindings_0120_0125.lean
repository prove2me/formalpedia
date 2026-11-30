-- Prove2me | Theorems.hex_67.hex_2a.Thm_Freiman_lowerHistory_bindings_0120_0125
-- name    : Freiman.lowerHistory_bindings_0120_0125
-- status  : Proved
-- author  : @tp
-- created : 2026-09-15T15:03:48.618358+00:00
-- url     : https://prove2.me/theorems/672a3d6d-6c57-4029-a801-67d55057acda
-- title:
--   Lower-history bindings for indices 120–124
-- statement:
--   For each original lower-history path at array index 120 through 124, its recorded alternative count equals the exact source DNF length, every selected record satisfies the original residual, premise and witness binding conditions, and the records cover every required alternative and endpoint branch. This is the restriction of lowerHistory_bindings_0100_0150 to this consecutive index interval.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026); global_selection.tex, lem:global-suffix-targets; history_certificates.tex, app:all-suffix-histories; verification/families/target_selection/verify_suffix_targets_independent.py; certificates/target_selection/all_suffix_histories_printed.json; role: all_suffix_histories_printed.json: paths/records

import Definitions.hex_78.hex_aa.Def_Freiman_lowerHistoryVerification
open Freiman

theorem Freiman.lowerHistory_bindings_0120_0125 : lowerHistoryBindingBatch 120 125 := by sorry
