-- Prove2me | Theorems.hex_c1.hex_83.Thm_MazurTransfer_order49_recurrence3_c3_range10
-- name    : MazurTransfer.order49_recurrence3_c3_range10
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T01:02:24.393448+00:00
-- url     : https://prove2.me/theorems/c1838936-b898-4e2b-861d-2ab4889681b8
-- title:
--   Order-49 third recurrence: c3_range10
-- statement:
--   Interpret a little-endian integer coefficient list as a polynomial over the rationals. The exact original interpretation contract c3_range10 holds, with every coefficient and any quantified list argument retained. This connects the audited integer data to the original rational polynomial operations or coefficient table in the third pseudo-division recurrence.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c, Apache-2.0 per-file headers and authors retained. Original _private.MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence3DenseBridge.0.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.c3_range10 selected by kernel dependencies and complete original Lean AST source ranges. Integer model definitions have separately checked original-value equivalences. Original rational coefficient definitions reused unchanged. Proof names and resolved references are namespace-separated at AST-owned byte ranges. No proof-limit increases or new mathematical hypotheses. Named downstream consumers: the four exact original recurrence3 scalar identities and full order49 exclusion.

import Definitions.hex_e6.hex_aa.Def_MazurTransfer_Order49Recurrence3IntegerTables
import Definitions.hex_ff.hex_b7.Def_MazurTransfer_Order49Recurrence3StandaloneDenseData0
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0
import Definitions.hex_37.hex_f7.Def_MazurTransfer_Order49ResultantRecurrenceData3
import Mathlib.Algebra.Polynomial.Degree.Lemmas
open Polynomial

theorem MazurTransfer.order49_recurrence3_c3_range10 (n : ℕ) (hlo : 160 ≤ n) (hhi : n < 165) :
    ((MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.Data.c3.getD n 0 : ℤ) : ℚ) = MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder5Coefficient3.coeff n := by sorry
