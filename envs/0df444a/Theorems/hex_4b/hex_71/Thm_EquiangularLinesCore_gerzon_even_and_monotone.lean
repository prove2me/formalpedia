-- Prove2me | Theorems.hex_4b.hex_71.Thm_EquiangularLinesCore_gerzon_even_and_monotone
-- name    : EquiangularLinesCore.gerzon_even_and_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:31:46.431366+00:00
-- url     : https://prove2.me/theorems/4b71dc7c-82c3-5464-8b64-c5c7844373f8
-- title:
--   Gerzon even and monotone: Theorem 1 (Universal Gerzon Evenness & Monotonicity):
-- statement:
--   Theorem 1 (Universal Gerzon Evenness & Monotonicity):
--       For EVERY dimension d : Nat, d * (d + 1) is even (so Gerzon's bound d*(d+1)/2 is exact),
--       and d1 <= d2 implies d1 * (d1 + 1) <= d2 * (d2 + 1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EquiangularLinesCore.gerzon_even_and_monotone` from `lean/EquiangularLinesCore.lean` (`ARR-2026-5F2W1TC6ZK93CSAG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Fixed-Angle Equiangular Line Bounds, Odd-q Compression Barriers, and Semidefinite Dual Certificates in Dimensions 18-23", AIRR.SCIENCE record ARR-2026-5F2W1TC6ZK93CSAG, https://airr.science/papers/ARR-2026-5F2W1TC6ZK93CSAG/ (DOI: 10.5281/zenodo.24652431) â€” lean/EquiangularLinesCore.lean#L12-L25

theorem EquiangularLinesCore.gerzon_even_and_monotone (d d1 d2 : Nat) (hle : d1 ≤ d2) :
    (d * (d + 1)) % 2 = 0 ∧ d1 * (d1 + 1) ≤ d2 * (d2 + 1) := by sorry
