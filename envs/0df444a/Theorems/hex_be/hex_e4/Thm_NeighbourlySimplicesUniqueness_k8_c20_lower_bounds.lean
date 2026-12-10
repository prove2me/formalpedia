-- Prove2me | Theorems.hex_be.hex_e4.Thm_NeighbourlySimplicesUniqueness_k8_c20_lower_bounds
-- name    : NeighbourlySimplicesUniqueness.k8_c20_lower_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:34:30.313539+00:00
-- url     : https://prove2.me/theorems/bee4b4de-8a53-59c7-b044-0a46fa943a91
-- title:
--   K8 c20 lower bounds: **Theorem 5(b) (Exact `k = 8` `c_2^0` Lower Bounds):**
-- statement:
--   **Theorem 5(b) (Exact `k = 8` `c_2^0` Lower Bounds):**
--       From the `c_2^0`-sensitive dual LP at `k = 8` (`g - 2 = 190`),
--       `190 * (60 * r - 36 * r2) <= 190 * (4 * c20) + 120` forces:
--         - `c20 >= 15` unconditionally (for `(r, r2) = (1, 0)`),
--         - `c20 >= 21` when `(r, r2) = (2, 1)`,
--         - `c20 >= 30` when `(r, r2) = (2, 0)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NeighbourlySimplicesUniqueness.k8_c20_lower_bounds` from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L145-L155

theorem NeighbourlySimplicesUniqueness.k8_c20_lower_bounds (r r2 c20 : Nat)
    (hcase : (r = 1 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 1))
    (hlp : 190 * (60 * r - 36 * r2) ≤ 190 * (4 * c20) + 120) :
    c20 ≥ 15 ∧ (r = 2 ∧ r2 = 1 → c20 ≥ 21) ∧ (r = 2 ∧ r2 = 0 → c20 ≥ 30) := by sorry
