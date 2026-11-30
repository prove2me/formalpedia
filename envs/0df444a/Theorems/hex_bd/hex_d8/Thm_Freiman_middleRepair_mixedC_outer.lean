-- Prove2me | Theorems.hex_bd.hex_d8.Thm_Freiman_middleRepair_mixedC_outer
-- name    : Freiman.middleRepair_mixedC_outer
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T14:29:13.134152+00:00
-- url     : https://prove2.me/theorems/bdd8ac5d-ddaa-4cc1-8fe8-0f623d342d93
-- title:
--   Report incoming-order repair: middleRepair_mixedC_outer
-- statement:
--   Report-normalized mixedC outer from the exact source family and explicit incoming-order boundary ledger.
-- source:
--   Freiman report, active m2b_body.tex lines 46–48 and §§2,8–9; immutable M2B coefficient catalog plus the explicit 146-entry incoming-order boundary pointer ledger.

import Definitions.hex_40.hex_4c.Def_Freiman_middleRepair

open Freiman

theorem Freiman.middleRepair_mixedC_outer :
    ∀ c : MiddleCore, middleRegular c → middleRepairGood c → middleRowCondition c .mixedC → middleOuter c (middleRepairRowChildren c .mixedC) := by
  sorry
