-- Prove2me | Theorems.hex_a7.hex_84.Thm_QuantumChemotaxis_T27_symmetric_breaking_iff_A_gt_d
-- name    : QuantumChemotaxis.T27_symmetric_breaking_iff_A_gt_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T06:56:04.196856+00:00
-- url     : https://prove2.me/theorems/a78417a7-e6ff-5ffe-a6f3-4dc10f9f271a
-- title:
--   T27 symmetric breaking iff A gt d: T27: Exact equivalence for beating ALL symmetric classical mixing:
-- statement:
--   T27: Exact equivalence for beating ALL symmetric classical mixing:
--       c_sat(A, d) > 2 <=> A^2 - d^2 > 0 <=> A > d (for A >= 1, d >= 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChemotaxis.T27_symmetric_breaking_iff_A_gt_d` from `lean/QuantumChemotaxis.lean` (`ARR-2026-013SZCYP3H84WADN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Cellular Chemotaxis: Saturation-Invariant Quantum Sensing, Irreducible Classical-Reset Breaking, and Dephasing-Induced Metrological Adva", AIRR.SCIENCE record ARR-2026-013SZCYP3H84WADN, https://airr.science/papers/ARR-2026-013SZCYP3H84WADN/ — lean/QuantumChemotaxis.lean#L411-L437

theorem QuantumChemotaxis.T27_symmetric_breaking_iff_A_gt_d (A d : Int) (hA : 1 ≤ A) (hd : 0 ≤ d) :
    (0 < A * A - d * d) ↔ (d < A) := by sorry
