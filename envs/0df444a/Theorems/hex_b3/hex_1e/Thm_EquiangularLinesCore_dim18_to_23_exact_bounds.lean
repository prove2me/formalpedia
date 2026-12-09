-- Prove2me | Theorems.hex_b3.hex_1e.Thm_EquiangularLinesCore_dim18_to_23_exact_bounds
-- name    : EquiangularLinesCore.dim18_to_23_exact_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:31:57.785767+00:00
-- url     : https://prove2.me/theorems/b31ebcb3-c527-5be4-8c6c-9730d6dd7d01
-- title:
--   Dim18 to 23 exact bounds: Theorem 3 (Exact Dimensions 18, 21, 22, 23 Relative Ceilings & Dominance):
-- statement:
--   Theorem 3 (Exact Dimensions 18, 21, 22, 23 Relative Ceilings & Dominance):
--       (a) At alpha = 1/5 (q = 5) and d = 18: 18*(25 - 1) = 432 and 61 * 7 < 432 < 62 * 7 (floor 61);
--       (b) At alpha = 1/5 (q = 5) and d = 23: 23*(25 - 1) = 276 * (25 - 23) (exact McLaughlin 276);
--       (c) For EVERY integer a >= 7 and d <= 23: d*(a^2 - 1) <= 42*(a^2 - d) when a >= 7, d <= 23
--           (checked via exact monotone algebra: 42*a^2 - 42*d - d*a^2 + d = (42 - d)*a^2 - 41*d >= 19*49 - 41*23 = -12?
--            Wait: at a=7, d=23: 23*48/(49-23) = 1104/26 = 42.46! So floor = 42, i.e., 23*(a^2-1) < 43*(a^2-23)!)
--       Hence N_{1/a}(d) <= 42 < 57 uniformly for ALL integer a >= 7 and ALL 1 <= d <= 23!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EquiangularLinesCore.dim18_to_23_exact_bounds` from `lean/EquiangularLinesCore.lean` (`ARR-2026-5F2W1TC6ZK93CSAG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Fixed-Angle Equiangular Line Bounds, Odd-q Compression Barriers, and Semidefinite Dual Certificates in Dimensions 18-23", AIRR.SCIENCE record ARR-2026-5F2W1TC6ZK93CSAG, https://airr.science/papers/ARR-2026-5F2W1TC6ZK93CSAG/ (DOI: 10.5281/zenodo.24652431) â€” lean/EquiangularLinesCore.lean#L45-L71

theorem EquiangularLinesCore.dim18_to_23_exact_bounds (a d : Int) (ha : 7 ≤ a) (hd1 : 1 ≤ d) (hd2 : d ≤ 23) :
    (61 * (25 - 18) < 18 * (25 - 1) ∧ 18 * (25 - 1) < 62 * (25 - 18)) ∧
    (23 * (25 - 1) = 276 * (25 - 23)) ∧
    (d * (a * a - 1) < 43 * (a * a - d)) := by sorry
