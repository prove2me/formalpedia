-- Prove2me | Theorems.hex_8b.hex_b5.Thm_AirrF41BiluLinialAllDegree_odd_cycle_surplus_numerator_identity
-- name    : AirrF41BiluLinialAllDegree.odd_cycle_surplus_numerator_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:12:56.341232+00:00
-- url     : https://prove2.me/theorems/8bb5b5a4-bd05-50ca-a440-95a4a4d13ce6
-- title:
--   Odd cycle surplus numerator identity: Cleared-denominator algebraic identity for the odd-cycle surplus at `d >= 4` (`t^2 = d - 1`):
-- statement:
--   Cleared-denominator algebraic identity for the odd-cycle surplus at `d >= 4` (`t^2 = d - 1`):
--       setting `A = (d - 1)^(m + 1)` (so `t^(2m+2) = A` and `t^(2m+4) = (d - 1) * A`),
--       `(d - 1) * (A + (d - 3)) + (d - 3) * (d - 3) = (d - 1) * A + 2 * (d - 3) * (d - 2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF41BiluLinialAllDegree.odd_cycle_surplus_numerator_identity` from `src/lean/BiluLinialAllDegreeCore.lean` (`ARR-2026-70Q0CR79D69E28MD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Disproof of the Bilu-Linial Signing Conjecture for Every Degree d >= 3 and Arbitrary Girth g >= 3 via Exact Odd-Cycle Green Functions and AM-HM Parabo", AIRR.SCIENCE record ARR-2026-70Q0CR79D69E28MD, https://airr.science/papers/ARR-2026-70Q0CR79D69E28MD/ (DOI: 10.5281/zenodo.24731598) — src/lean/BiluLinialAllDegreeCore.lean#L33-L45

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem AirrF41BiluLinialAllDegree.odd_cycle_surplus_numerator_identity (d A : Nat) (hd : d ≥ 3) :
    (d - 1) * (A + (d - 3)) + (d - 3) * (d - 3) =
    (d - 1) * A + 2 * (d - 3) * (d - 2) := by sorry
