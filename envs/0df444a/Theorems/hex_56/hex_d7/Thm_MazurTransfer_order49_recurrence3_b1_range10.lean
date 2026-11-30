-- Prove2me | Theorems.hex_56.hex_d7.Thm_MazurTransfer_order49_recurrence3_b1_range10
-- name    : MazurTransfer.order49_recurrence3_b1_range10
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T01:00:05.252071+00:00
-- url     : https://prove2.me/theorems/56d7fe77-3254-4e04-b890-8fcaf21e016c
-- title:
--   Order-49 third recurrence: b1_range10
-- statement:
--   Interpret a little-endian integer coefficient list as a polynomial over the rationals. The exact original interpretation contract b1_range10 holds, with every coefficient and any quantified list argument retained. This connects the audited integer data to the original rational polynomial operations or coefficient table in the third pseudo-division recurrence.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c, Apache-2.0 per-file headers and authors retained. Original _private.MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence3DenseBridge.0.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.b1_range10 selected by kernel dependencies and complete original Lean AST source ranges. Integer model definitions have separately checked original-value equivalences. Original rational coefficient definitions reused unchanged. Proof names and resolved references are namespace-separated at AST-owned byte ranges. No proof-limit increases or new mathematical hypotheses. Named downstream consumers: the four exact original recurrence3 scalar identities and full order49 exclusion.

import Definitions.hex_e6.hex_aa.Def_MazurTransfer_Order49Recurrence3IntegerTables
import Definitions.hex_ff.hex_b7.Def_MazurTransfer_Order49Recurrence3StandaloneDenseData0
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
import Definitions.hex_70.hex_46.Def_MazurTransfer_Order49ResultantRecurrenceData2
import Mathlib.Algebra.Polynomial.Degree.Lemmas
open Polynomial

theorem MazurTransfer.order49_recurrence3_b1_range10 (n : ℕ) (hlo : 160 ≤ n) (hhi : n < 176) :
    ((MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.Data.b1.getD n 0 : ℤ) : ℚ) = MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder4Coefficient1.coeff n := by sorry
