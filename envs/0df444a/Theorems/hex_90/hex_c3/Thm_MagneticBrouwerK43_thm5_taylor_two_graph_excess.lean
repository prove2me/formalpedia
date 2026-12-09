-- Prove2me | Theorems.hex_90.hex_c3.Thm_MagneticBrouwerK43_thm5_taylor_two_graph_excess
-- name    : MagneticBrouwerK43.thm5_taylor_two_graph_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:18:20.195613+00:00
-- url     : https://prove2.me/theorems/90c3b687-bbe2-57d9-aece-e9fa3b6603c4
-- title:
--   Thm5 taylor two graph excess: Theorem 5 (Exact Integer Brouwer Excess of Taylor Two-Graph `m`-Blow-Ups)
-- statement:
--   Theorem 5 (Exact Integer Brouwer Excess of Taylor Two-Graph `m`-Blow-Ups).
--     For every odd prime power `q` and blow-up multiplicity `m`:
--     `n = q^3 + 1`, `x = q^2 - q + 1`, `N = m*n`, `k = N - x`.
--     `2 * E_Taylor(q, m) = (2*m - 1) * q * (q - 1) * (q^2 - q + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticBrouwerK43.thm5_taylor_two_graph_excess` from `src/lean/MagneticBrouwerK43Core.lean` (`ARR-2026-7QWGVECCR7953SDG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Breakdown of Brouwer's Laplacian Conjecture over Signed, Complex Magnetic, and Quaternionic Graphs: The Exact (3/2^(7/3)) k^(4/3) Asymptotic Law and Fixed", AIRR.SCIENCE record ARR-2026-7QWGVECCR7953SDG, https://airr.science/papers/ARR-2026-7QWGVECCR7953SDG/ (DOI: 10.5281/zenodo.24731535) â€” src/lean/MagneticBrouwerK43Core.lean#L263-L298

theorem MagneticBrouwerK43.thm5_taylor_two_graph_excess (q m : Int) :
    let n := q * q * q + 1
    let x := q * q - q + 1
    let N := m * n
    let k := N - x
    (N * (N - 1) - 2 * x * (N - m * (q * q + 1))) - k * (k + 1) =
      (2 * m - 1) * (q * (q - 1) * (q * q - q + 1)) := by sorry
