-- Prove2me | Theorems.hex_ca.hex_49.Thm_VHC_CookScan_check_format_in_P
-- name    : VHC.CookScan.check_format_in_P
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T20:08:54.47215+00:00
-- url     : https://prove2.me/theorems/ca499dea-9d2a-5671-8a37-a0d5099f90d9
-- title:
--   Linear-time Cook-machine recognition of two-certificate input format
-- statement:
--   Over finite instance and certificate alphabets, the language of all correctly tagged triples with two separators belongs to Cook’s one-tape class P. The three components may independently be empty.

import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P

theorem VHC.CookScan.check_format_in_P {A B : Type} [Fintype A] [Fintype B] : BudgetCoreExchange.checkLang₂ (fun (_ : List A) (_ _ : List B) => True) ∈ CookPvsNP.P (Option (A ⊕ B)) := by sorry
