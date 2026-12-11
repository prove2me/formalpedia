-- Prove2me | Theorems.hex_a4.hex_5d.Thm_SchmidtHolonomyMatching_T31_all_d_ge_5_two_angle_lower_bound
-- name    : SchmidtHolonomyMatching.T31_all_d_ge_5_two_angle_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:33:51.365871+00:00
-- url     : https://prove2.me/theorems/a45d6913-b914-51c0-864f-4cfa61536e90
-- title:
--   T31 all d ge 5 two angle lower bound: T31: COMPLETE ALL-d >= 5 LOWER BOUND FOR BOTH REGIMES r >= 1/d (t = 1) AND r <= 1/d (t = 1/(d-1))
-- statement:
--   T31: COMPLETE ALL-d >= 5 LOWER BOUND FOR BOTH REGIMES r >= 1/d (t = 1) AND r <= 1/d (t = 1/(d-1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T31_all_d_ge_5_two_angle_lower_bound` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L303-L334

theorem SchmidtHolonomyMatching.T31_all_d_ge_5_two_angle_lower_bound (d a b : Int)
    (hd : 5 ≤ d) (_ha : 0 ≤ a) (_hb : 0 < b) :
    (b ≤ d * a →
      (d * d + d - 1) * (b + (d - 1) * a) ≤ (2 * d - 1) * (b + (d * d - 1) * a)) ∧
    (d * a ≤ b →
      (d * d + d - 1) * (d - 1) * (b + (d - 1) * a)
      ≤ (2 * d - 1) * ((d * d - 3 * d + 3) * b + (3 * d * d - 5 * d + 1) * a)) := by sorry
