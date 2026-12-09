-- Prove2me | Theorems.hex_5f.hex_cd.Thm_MagneticBrouwerK43_thm6_singer_etf_excess
-- name    : MagneticBrouwerK43.thm6_singer_etf_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:18:56.083204+00:00
-- url     : https://prove2.me/theorems/5fcd1c21-e60c-5e72-9425-c4e3aca8142d
-- title:
--   Thm6 singer etf excess: Theorem 6 (Exact Integer Brouwer Excess of `PG(3, q)` Singer Difference-Set `m`-Blow-Ups
-- statement:
--   Theorem 6 (Exact Integer Brouwer Excess of `PG(3, q)` Singer Difference-Set `m`-Blow-Ups
--     and Strict Secondary-Order Improvement over Taylor at `m = 2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticBrouwerK43.thm6_singer_etf_excess` from `src/lean/MagneticBrouwerK43Core.lean` (`ARR-2026-7QWGVECCR7953SDG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Breakdown of Brouwer's Laplacian Conjecture over Signed, Complex Magnetic, and Quaternionic Graphs: The Exact (3/2^(7/3)) k^(4/3) Asymptotic Law and Fixed", AIRR.SCIENCE record ARR-2026-7QWGVECCR7953SDG, https://airr.science/papers/ARR-2026-7QWGVECCR7953SDG/ (DOI: 10.5281/zenodo.24731535) â€” src/lean/MagneticBrouwerK43Core.lean#L300-L351

theorem MagneticBrouwerK43.thm6_singer_etf_excess (q m : Int) (hq : 1 ≤ q) :
    let n := q * q * q + q * q + q + 1
    let x := q * q + q + 1
    let N := m * n
    let k := N - x
    ((N * (N - 1) - 2 * x * (N - m * (q * q + 1))) - k * (k + 1) =
      (2 * m - 1) * (q * q * q * q) - 2 * (q * q * q) + (2 * m - 2) * (q * q) - q) ∧
    (0 < (3 * (q * q * q * q) - 2 * (q * q * q) + 2 * (q * q) - q) -
         3 * (q * (q - 1) * (q * q - q + 1))) := by sorry
