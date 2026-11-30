-- Prove2me | Theorems.hex_d4.hex_b9.Thm_MazurTransfer_order49_resultant_recurrence_3
-- name    : MazurTransfer.order49_resultant_recurrence_3
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T19:29:45.599657+00:00
-- url     : https://prove2.me/theorems/d4b94c10-7f96-4bb3-b509-6df0ddddf6c3
-- title:
--   Order-49 bounded-resultant arithmetic recurrence 3
-- statement:
--   Work in the bivariate polynomial ring $\mathbb Q[T][X]$. Let $R_i$, $Q_i$ and $\varepsilon_i$ denote the fixed remainders, quotient polynomials and exceptional factors in the separately published order-seven branch-zero data. For $1\leq i\leq7$, let $a_i=[X^{8-i}]R_i$. Then the exact recurrence at step 3 is
--
--   $$
--   a_{4}^2R_{3}=R_{4}Q_{3}+a_{3}^2\varepsilon_{3}R_{5}.
--   $$
--
--   This is an unconditional equality of the fixed full polynomials, including all coefficients. It is one of seven arithmetic identities used to telescope the bounded resultant certificate for the order-49 exclusion. It makes no rational-point or torsion assumption.
-- source:
--   User MazurTheorem WIP at 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. Exact original MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence3_checked in MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence3.lean, declaration range 370-391. The complete original source is checked in the exact order49 tower. The formal target is exactly its original recurrence Prop, whose mathematical definition is preserved byte-for-byte in the public data files. Apache-2.0 provenance retained. Named downstream consumer: MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.generic_resultant_eq_resultantFactorData. Publication dependency repair: the exact recurrence requires only its original data shard 3 and its predecessors, rather than the unused later recurrence data through step6. The formal theorem bytes are unchanged.

import Definitions.hex_37.hex_f7.Def_MazurTransfer_Order49ResultantRecurrenceData3

theorem MazurTransfer.order49_resultant_recurrence_3 :
MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence3 := by sorry
