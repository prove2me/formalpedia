-- Prove2me | Theorems.hex_ae.hex_f3.Thm_UnconditionalPebbling_theorem_1_2_binary_decomp
-- name    : UnconditionalPebbling.theorem_1_2_binary_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:22.125244+00:00
-- url     : https://prove2.me/theorems/aef3e76d-8150-5f59-888a-452806993a73
-- title:
--   Theorem 1 2 binary decomp: **Theorem 1.2(b) (Binary-Decomposition Identity for Almost-Stacked `(1, 0, ..., 0, 2^k - 5)` on `P_k`):**
-- statement:
--   **Theorem 1.2(b) (Binary-Decomposition Identity for Almost-Stacked `(1, 0, ..., 0, 2^k - 5)` on `P_k`):**
--       For EVERY `k ≥ 4`, `2^(k - 1) - 4 = ∑_{j=2}^{k-2} 2^j`, certifying the exact stacking cascade
--       `(1, 0, ..., 0, 2^k - 5) → (1, 0, ..., 0, 2^(k-1) - 4, 0) → (2, 1, ..., 1, 0, 0) → stacked at k - 4`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnconditionalPebbling.theorem_1_2_binary_decomp` from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1644-L1660

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.theorem_1_2_binary_decomp (k : Nat) (hk : 4 ≤ k) :
    natSum (k - 3) (fun j => 2 ^ (j + 2)) = 2 ^ (k - 1) - 4 := by sorry
