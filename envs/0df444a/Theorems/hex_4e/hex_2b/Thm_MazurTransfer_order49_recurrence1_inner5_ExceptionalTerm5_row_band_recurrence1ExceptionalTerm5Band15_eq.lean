-- Prove2me | Theorems.hex_4e.hex_2b.Thm_MazurTransfer_order49_recurrence1_inner5_ExceptionalTerm5_row_band_recurrence1ExceptionalTerm5Band15_eq
-- name    : MazurTransfer.order49_recurrence1_inner5_ExceptionalTerm5_row_band_recurrence1ExceptionalTerm5Band15_eq
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T09:08:31.293398+00:00
-- url     : https://prove2.me/theorems/4e2b8f7f-6f68-4ee7-a3f5-eb9aef970c9b
-- title:
--   First recurrence ExceptionalTerm5: recurrence1ExceptionalTerm5Band15 eq
-- statement:
--   Let $U_i,V_i\in\mathbb{Q}[t]$ be the two original row or band polynomials specified in the formal statement for ExceptionalTerm5 in the first order-49 pseudo-division recurrence. Establish the unconditional identity
--   \[U_i=V_i.\]
--   This identity supplies one exact original row or band in the product certificate and preserves every original coefficient.
-- source:
--   User MazurTheorem WIP54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original _private.MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence1ExceptionalTerm5.0.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm5Band15_eq. The original normalized identity timed out after300s; its original row and band kernel dependencies now select smaller closed proof contracts. Exact complete original Lean AST signature and proof-command ranges are retained, with checked resolved-reference changes only. Newly exported pure helper values are independently kernel-reflexivity compared against actual original constants. No proof is included in that data package. Apache-2.0 attribution is preserved. Named downstream consumers: normalized inner5 exact certificate, first-recurrence certificate, bounded-resultant nonvanishing and full every-curve order49 exclusion.

import Definitions.hex_cd.hex_e1.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart0
import Definitions.hex_ec.hex_5c.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart1
import Definitions.hex_ad.hex_3a.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart2
import Definitions.hex_0b.hex_35.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart3
import Definitions.hex_4f.hex_4d.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart4
import Definitions.hex_7c.hex_56.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart5
import Definitions.hex_e4.hex_58.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart6
import Definitions.hex_48.hex_e2.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart7
import Definitions.hex_50.hex_f9.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm5ExactRowBandDataPart8
import Definitions.hex_49.hex_f2.Def_MazurTransfer_Order49Recurrence1Inner5ExactHelperData
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial

theorem MazurTransfer.order49_recurrence1_inner5_ExceptionalTerm5_row_band_recurrence1ExceptionalTerm5Band15_eq :
    MazurTransfer.Order49Recurrence1ExceptionalTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm5Band15 = MazurTransfer.Order49Recurrence1Inner5ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm5Block15 := by sorry
