-- Prove2me | Theorems.hex_93.hex_f0.Thm_MazurTransfer_order49_recurrence1_inner0_exact_helper_ExceptionalTerm0_eq
-- name    : MazurTransfer.order49_recurrence1_inner0_exact_helper_ExceptionalTerm0_eq
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T09:28:24.827986+00:00
-- url     : https://prove2.me/theorems/93f050e6-d7ec-4b70-a23c-ebc1486530c2
-- title:
--   First recurrence coefficient 0: ExceptionalTerm0 eq
-- statement:
--   Establish the exact original unconditional polynomial equality recurrence1ExceptionalTerm0_eq over the rational polynomial ring. All polynomial values are independently kernel compared with the pinned originals. No hypothesis or coefficient is changed. Formalization Note: a proof-free generic one-field equality certificate represents precisely this equality; equivalence is kernel checked in both directions.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm0_eq. Apache-2.0 attribution preserved. Exact original complete Lean AST signature and resolved references retain every operand. Newly exported values have independent kernel-reflexivity audits, and the original theorem type is independently kernel compared with the copied equality before publication. Logical equivalence of a generic certificate is claimed, not definitional equality; its definition contains no constructed equality proof. Named downstream consumers: unchanged normalized coefficient 0, first recurrence, bounded resultant nonvanishing and full every-curve order49 exclusion.

import Definitions.hex_65.hex_32.Def_MazurTransfer_ExactEqualityCertificate
import Definitions.hex_1a.hex_56.Def_MazurTransfer_Order49Recurrence1Inner0ExactHelperDataPart2
import Definitions.hex_8c.hex_41.Def_MazurTransfer_Order49Recurrence1NormalizedData
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial

theorem MazurTransfer.order49_recurrence1_inner0_exact_helper_ExceptionalTerm0_eq : MazurTransfer.ExactEqualityCertificate
    (MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1Exceptional * MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1Remainder30)
    (MazurTransfer.Order49Recurrence1Inner0ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm0) := by sorry
