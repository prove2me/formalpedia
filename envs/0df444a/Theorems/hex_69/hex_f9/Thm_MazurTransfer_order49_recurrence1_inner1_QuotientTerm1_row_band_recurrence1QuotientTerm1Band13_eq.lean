-- Prove2me | Theorems.hex_69.hex_f9.Thm_MazurTransfer_order49_recurrence1_inner1_QuotientTerm1_row_band_recurrence1QuotientTerm1Band13_eq
-- name    : MazurTransfer.order49_recurrence1_inner1_QuotientTerm1_row_band_recurrence1QuotientTerm1Band13_eq
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T09:49:49.546059+00:00
-- url     : https://prove2.me/theorems/69f9af0c-529f-41f0-beb7-80634047178e
-- title:
--   First recurrence QuotientTerm1: recurrence1QuotientTerm1Band13 eq
-- statement:
--   Let $U_i,V_i\in\mathbb{Q}[t]$ be the two original row or band polynomials specified in the formal statement for QuotientTerm1 in the first order-49 pseudo-division recurrence. Establish the unconditional identity
--   \[U_i=V_i.\]
--   This identity supplies one exact original row or band in the product certificate and preserves every original coefficient.
-- source:
--   User MazurTheorem WIP54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Band13_eq. The original normalized identity timed out after300s; its original row and band kernel dependencies now select smaller closed proof contracts. Exact complete original Lean AST signature and proof-command ranges are retained, with checked resolved-reference changes only. Newly exported pure helper values are independently kernel-reflexivity compared against actual original constants. No proof is included in that data package. Apache-2.0 attribution is preserved. Named downstream consumers: normalized coefficient 1 exact certificate, first-recurrence certificate, bounded-resultant nonvanishing and full every-curve order49 exclusion.

import Definitions.hex_48.hex_08.Def_MazurTransfer_Order49Recurrence1Inner1ExactHelperDataPart2
import Definitions.hex_c2.hex_b4.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart0
import Definitions.hex_d4.hex_eb.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart1
import Definitions.hex_92.hex_b4.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart10
import Definitions.hex_e9.hex_83.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart11
import Definitions.hex_a9.hex_94.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart2
import Definitions.hex_88.hex_31.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart3
import Definitions.hex_26.hex_70.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart4
import Definitions.hex_6f.hex_af.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart5
import Definitions.hex_a9.hex_fd.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart6
import Definitions.hex_63.hex_57.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart7
import Definitions.hex_db.hex_5b.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart8
import Definitions.hex_23.hex_4b.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart9
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial

theorem MazurTransfer.order49_recurrence1_inner1_QuotientTerm1_row_band_recurrence1QuotientTerm1Band13_eq :
    MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Band13 = MazurTransfer.Order49Recurrence1Inner1ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Block13 := by sorry
