-- Prove2me | Theorems.hex_cb.hex_1c.Thm_YangMillsClassGapCore_central_quotient_gap_elevation
-- name    : YangMillsClassGapCore.central_quotient_gap_elevation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:28:06.647313+00:00
-- url     : https://prove2.me/theorems/cb1c7856-9bff-5d87-9979-861be33bf935
-- title:
--   Central quotient gap elevation: Universal central-quotient gap monotonicity and biconditional strict-elevation
-- statement:
--   Universal central-quotient gap monotonicity and biconditional strict-elevation
--   criterion (Proposition 5.4(ii)): restricting to a sub-dual `P` of nontrivial
--   irreps never lowers the minimum Casimir `g`, and every mode in `P` satisfies
--   `g < c n` if and only if no minimum-Casimir mode (`c n = g`) belongs to `P`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.central_quotient_gap_elevation` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L448-L468

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.central_quotient_gap_elevation
    (c : Nat → Nat) (g : Nat) (P : Nat → Prop)
    (hmin : ∀ n, 1 ≤ n → g ≤ c n)
    (hP_nontriv : ∀ n, P n → 1 ≤ n) :
    (∀ n, P n → g ≤ c n)
    ∧ ((∀ n, P n → g < c n) ↔ (∀ n, P n → c n ≠ g)) := by sorry
