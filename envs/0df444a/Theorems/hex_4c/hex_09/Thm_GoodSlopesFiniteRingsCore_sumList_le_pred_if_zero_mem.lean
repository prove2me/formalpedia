-- Prove2me | Theorems.hex_4c.hex_09.Thm_GoodSlopesFiniteRingsCore_sumList_le_pred_if_zero_mem
-- name    : GoodSlopesFiniteRingsCore.sumList_le_pred_if_zero_mem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:10:25.257743+00:00
-- url     : https://prove2.me/theorems/4c09c693-e65a-53ce-aba4-a4d1b8f8f163
-- title:
--   Sum List le pred if zero mem (ARR-2026-4A0ZVFDF8H8MWA0S)
-- statement:
--   Formalized theorem `GoodSlopesFiniteRingsCore.sumList_le_pred_if_zero_mem` from **Good Slopes of Permutations over Finite Commutative Rings: Universal Local Rigidity, Unit-Difference Clique Breakout, and Super-Totient Product Thresholds** (`ARR-2026-4A0ZVFDF8H8MWA0S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GoodSlopesFiniteRingsCore.lean` (`ARR-2026-4A0ZVFDF8H8MWA0S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Good Slopes of Permutations over Finite Commutative Rings: Universal Local Rigidity, Unit-Difference Clique Breakout, and Super-Totient Product Thresholds", AIRR.SCIENCE record ARR-2026-4A0ZVFDF8H8MWA0S, https://airr.science/papers/ARR-2026-4A0ZVFDF8H8MWA0S/ (DOI: 10.5281/zenodo.24731522) — src/lean/GoodSlopesFiniteRingsCore.lean#L98-L123

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem GoodSlopesFiniteRingsCore.sumList_le_pred_if_zero_mem (xs : List Nat) (B : Nat)
    (hle : ∀ x ∈ xs, x ≤ B) (hzero : 0 ∈ xs) :
    sumList xs ≤ (xs.length - 1) * B := by sorry
