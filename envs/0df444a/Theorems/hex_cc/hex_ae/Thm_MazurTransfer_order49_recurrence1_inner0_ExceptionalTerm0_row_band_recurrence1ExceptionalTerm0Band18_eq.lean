-- Prove2me | Theorems.hex_cc.hex_ae.Thm_MazurTransfer_order49_recurrence1_inner0_ExceptionalTerm0_row_band_recurrence1ExceptionalTerm0Band18_eq
-- name    : MazurTransfer.order49_recurrence1_inner0_ExceptionalTerm0_row_band_recurrence1ExceptionalTerm0Band18_eq
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T09:47:46.033205+00:00
-- url     : https://prove2.me/theorems/ccae3512-eba7-4589-a9e4-23a4679977ee
-- title:
--   First recurrence ExceptionalTerm0: recurrence1ExceptionalTerm0Band18 eq
-- statement:
--   Let $U_i,V_i\in\mathbb{Q}[t]$ be the two original row or band polynomials specified in the formal statement for ExceptionalTerm0 in the first order-49 pseudo-division recurrence. Establish the unconditional identity
--   \[U_i=V_i.\]
--   This identity supplies one exact original row or band in the product certificate and preserves every original coefficient.
-- source:
--   User MazurTheorem WIP54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original _private.MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence1ExceptionalTerm0.0.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm0Band18_eq. The original normalized identity timed out after300s; its original row and band kernel dependencies now select smaller closed proof contracts. Exact complete original Lean AST signature and proof-command ranges are retained, with checked resolved-reference changes only. Newly exported pure helper values are independently kernel-reflexivity compared against actual original constants. No proof is included in that data package. Apache-2.0 attribution is preserved. Named downstream consumers: normalized coefficient 0 exact certificate, first-recurrence certificate, bounded-resultant nonvanishing and full every-curve order49 exclusion.

import Definitions.hex_8a.hex_40.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart0
import Definitions.hex_c5.hex_8d.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart1
import Definitions.hex_16.hex_17.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart2
import Definitions.hex_14.hex_af.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart3
import Definitions.hex_59.hex_cf.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart4
import Definitions.hex_46.hex_07.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart5
import Definitions.hex_45.hex_8d.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart6
import Definitions.hex_01.hex_d5.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart7
import Definitions.hex_d4.hex_e0.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm0ExactRowBandDataPart8
import Definitions.hex_1a.hex_56.Def_MazurTransfer_Order49Recurrence1Inner0ExactHelperDataPart2
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial

theorem MazurTransfer.order49_recurrence1_inner0_ExceptionalTerm0_row_band_recurrence1ExceptionalTerm0Band18_eq :
    MazurTransfer.Order49Recurrence1ExceptionalTerm0ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm0Band18 = MazurTransfer.Order49Recurrence1Inner0ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm0Block18 := by sorry
