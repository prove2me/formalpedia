-- Prove2me | Theorems.hex_57.hex_a0.Thm_MazurTransfer_order49_recurrence1_inner1_exact_helper_ExceptionalTerm1_eq
-- name    : MazurTransfer.order49_recurrence1_inner1_exact_helper_ExceptionalTerm1_eq
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T09:29:01.743402+00:00
-- url     : https://prove2.me/theorems/57a0c0b0-c1fe-4b45-a1bb-0c5b6efcb47f
-- title:
--   First recurrence coefficient 1: ExceptionalTerm1 eq
-- statement:
--   Establish the exact original unconditional polynomial equality recurrence1ExceptionalTerm1_eq over the rational polynomial ring. All polynomial values are independently kernel compared with the pinned originals. No hypothesis or coefficient is changed. Formalization Note: a proof-free generic one-field equality certificate represents precisely this equality; equivalence is kernel checked in both directions.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c; exact original MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1_eq. Apache-2.0 attribution preserved. Exact original complete Lean AST signature and resolved references retain every operand. Newly exported values have independent kernel-reflexivity audits, and the original theorem type is independently kernel compared with the copied equality before publication. Logical equivalence of a generic certificate is claimed, not definitional equality; its definition contains no constructed equality proof. Named downstream consumers: unchanged normalized coefficient 1, first recurrence, bounded resultant nonvanishing and full every-curve order49 exclusion.

import Definitions.hex_65.hex_32.Def_MazurTransfer_ExactEqualityCertificate
import Definitions.hex_47.hex_93.Def_MazurTransfer_Order49Recurrence1Inner1ExactHelperDataPart3
import Definitions.hex_8c.hex_41.Def_MazurTransfer_Order49Recurrence1NormalizedData
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
open Polynomial

theorem MazurTransfer.order49_recurrence1_inner1_exact_helper_ExceptionalTerm1_eq : MazurTransfer.ExactEqualityCertificate
    (MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1Exceptional * MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1Remainder31)
    (MazurTransfer.Order49Recurrence1Inner1ExactHelperData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1) := by sorry
