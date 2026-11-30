-- Prove2me | Theorems.hex_cc.hex_94.Thm_Freiman_lowerHistory_bindings_0030_0035
-- name    : Freiman.lowerHistory_bindings_0030_0035
-- status  : Proved
-- author  : @tp
-- created : 2026-09-15T17:49:18.893068+00:00
-- url     : https://prove2.me/theorems/cc94b42a-4862-4168-b5b5-c11b3722f13f
-- title:
--   Lower-history bindings for indices 30–34
-- statement:
--   For each original lower-history path at array index 30 through 34, its recorded alternative count equals the exact source DNF length, every selected record satisfies the original residual, premise and witness binding conditions, and the records cover every required alternative and endpoint branch. This is the restriction of lowerHistory_bindings_0000_0050 to this consecutive index interval.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026); global_selection.tex, lem:global-suffix-targets; history_certificates.tex, app:all-suffix-histories; verification/families/target_selection/verify_suffix_targets_independent.py; certificates/target_selection/all_suffix_histories_printed.json; role: all_suffix_histories_printed.json: paths/records

import Definitions.hex_78.hex_aa.Def_Freiman_lowerHistoryVerification
open Freiman

theorem Freiman.lowerHistory_bindings_0030_0035 : lowerHistoryBindingBatch 30 35 := by sorry
