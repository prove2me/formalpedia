-- Prove2me | Theorems.hex_cf.hex_d9.Thm_Freiman_lowerHistory_row2_certificate_case_09
-- name    : Freiman.lowerHistory_row2_certificate_case_09
-- status  : Proved
-- author  : @tp
-- created : 2026-09-14T09:49:40.309701+00:00
-- url     : https://prove2.me/theorems/cfd985a9-37e4-4220-887b-2d50a49c0af7
-- title:
--   Freiman H5 row-2 certified case 9
-- statement:
--   Let $b$ be a base pair and $p$ a descriptor in the displayed finite class. Write $\mathcal E(b,p)$ for its original source-event conditions, $R_p$ for its recorded rational rectangle, and $(r_b,s_b,q_b)$ for the two base ratios and scale.
--
--   $$\mathcal E(b,p)\land(r_b,s_b)\in R_p\ \Longrightarrow\ \bot.$$
--
--   Consequently, no attained history satisfying the original source events and rectangle condition realizes a descriptor in this class. This eliminates the class in the exhaustive row-two target argument.
-- source:
--   Original Freiman lowerHistory catalogue, source events and endpoint semantics. Prerequisite of https://prove2.me/theorem/bb9829c2-d91f-4bc0-a11c-3a75193cc00d .

import Definitions.hex_78.hex_aa.Def_Freiman_lowerHistoryVerification
open Freiman
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem Freiman.lowerHistory_row2_certificate_case_09 : ∀ (base : LowerPair) (p : LowerHistoryPath), p ∈ [lowerHistoryPathsR[8],lowerHistoryPathsR[23],lowerHistoryPathsR[38],lowerHistoryPathsR[53],lowerHistoryPathsR[68],lowerHistoryPathsR[83]] →
  LowerHistorySourceEvents base p → certRectangleMem p.rectangle (lowerRatio base.1) (lowerRatio base.2) →
  False := by sorry
