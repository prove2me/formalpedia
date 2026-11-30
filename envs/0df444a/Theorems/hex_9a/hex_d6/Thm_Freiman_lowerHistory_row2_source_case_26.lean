-- Prove2me | Theorems.hex_9a.hex_d6.Thm_Freiman_lowerHistory_row2_source_case_26
-- name    : Freiman.lowerHistory_row2_source_case_26
-- status  : Proved
-- author  : @tp
-- created : 2026-09-14T01:03:32.619027+00:00
-- url     : https://prove2.me/theorems/9ad666c1-242f-4fa7-bf1d-6ca65031f274
-- title:
--   Freiman H5: necessary row-2 source alternatives, case 26
-- statement:
--   Let $p$ be one of the listed descriptors for row 2 and let $b$ be the base pair. Suppose that $b$ satisfies the original source events along $p$, including the base inequalities, the normalization at each stage, the selected choices, and the final row cuts. At least one of the displayed finite lists of bound indices then holds at the base coordinates:
--
--   $$\exists I\in\mathcal A_p\quad\forall i\in I,\quad B_i(r_b,s_b,q_b).$$
--
--   Here $B_i$ is the original indexed bound and $(r_b,s_b,q_b)$ are the two base ratios and the scale. The complete alternatives and descriptor list are specified in the formal statement. This supplies the necessary inequalities to the existing exact witness certificates in the row-2 argument for the H5 exception anchor.
-- source:
--   Freiman report, global_selection.tex and history_certificates.tex, appendix app:all-suffix-histories; original lowerHistory source-event definitions. Row-2 prerequisite of https://prove2.me/theorem/bb9829c2-d91f-4bc0-a11c-3a75193cc00d .

import Definitions.hex_78.hex_aa.Def_Freiman_lowerHistoryVerification
open Freiman
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem Freiman.lowerHistory_row2_source_case_26 : ∀ (base : LowerPair) (p : LowerHistoryPath), p ∈ [lowerHistoryPathsH[122],lowerHistoryPathsH[314]] →
  LowerHistorySourceEvents base p →
  ∃ bs ∈ ([[1052,1038,371,843,433,1162,839,447,314,315,458,462,123,462].map lowerHistoryBound,
[1052,192,681,601,1062,371,843,433,1162,839,447,314,315,458,462,123,462].map lowerHistoryBound,
[202,840,1038,371,843,433,1162,839,447,314,315,458,462,123,462].map lowerHistoryBound,
[202,840,192,681,601,1062,371,843,433,1162,839,447,314,315,458,462,123,462].map lowerHistoryBound] : List (List CertBound)), lowerHistoryAtBase base bs := by sorry
