-- Prove2me | Theorems.hex_b8.hex_a2.Thm_SinkhornTropicalCore_circulant_L_cycle_gap_identity
-- name    : SinkhornTropicalCore.circulant_L_cycle_gap_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:05:39.172514+00:00
-- url     : https://prove2.me/theorems/b8a277f4-83aa-5e89-a1a1-0deb150ffc9e
-- title:
--   Circulant L cycle gap identity: Theorem 7 (Exact Circulant L-Cycle Singular-Value Gap Identity):
-- statement:
--   Theorem 7 (Exact Circulant L-Cycle Singular-Value Gap Identity):
--       For `P = (1 - p) I + p S` (`p = a / d`, `1 - p = (d - a) / d`) and cosine `cos(2π/L) = c / s`,
--       the squared singular value satisfies in cleared-denominator form:
--       `s * d² - (s * ((d - a)² + a²) + 2 * c * a * (d - a)) = 2 * a * (d - a) * (s - c)`
--       (Theorem 5.1(b), yielding `1 - σ₂² = 2 p (1 - p) (1 - cos(2π/L)) = 4 sin²(π/L) p(1-p)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.circulant_L_cycle_gap_identity` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L285-L303

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.circulant_L_cycle_gap_identity (d a s c : Int) :
    s * (d * d) - (s * ((d - a) * (d - a) + a * a) + 2 * c * a * (d - a)) =
    2 * a * (d - a) * (s - c) := by sorry
