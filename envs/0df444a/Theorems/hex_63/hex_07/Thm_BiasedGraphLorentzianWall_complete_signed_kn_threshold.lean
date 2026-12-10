-- Prove2me | Theorems.hex_63.hex_07.Thm_BiasedGraphLorentzianWall_complete_signed_kn_threshold
-- name    : BiasedGraphLorentzianWall.complete_signed_kn_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:59:04.046389+00:00
-- url     : https://prove2.me/theorems/630746af-ca0d-51c3-880f-875e099ebe3c
-- title:
--   Complete signed kn threshold: Theorem 5.1 (Exact `n = 5 -> 6` phase transition for all-negative `K_n`):
-- statement:
--   Theorem 5.1 (Exact `n = 5 -> 6` phase transition for all-negative `K_n`):
--       Since every negative cycle in simple `(K_n, -)` has length `>= 3`, the maximum number of
--       vertex-disjoint negative components satisfies `n / 3 <= 1` for `n <= 5` (so `alpha` factors
--       out as `alpha^1`, yielding `Lor = RS = (0, +inf)`), whereas for every `n >= 6`, `n / 3 >= 2`
--       and `(K_n, -)` contains `H_{2,2}^{Z_2}` as an exact signed minor, collapsing `RS` to `{4}`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.complete_signed_kn_threshold` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L211-L218

theorem BiasedGraphLorentzianWall.complete_signed_kn_threshold (n : Nat) :
    (n ≤ 5 → n / 3 ≤ 1) ∧ (n ≥ 6 → n / 3 ≥ 2) := by sorry
