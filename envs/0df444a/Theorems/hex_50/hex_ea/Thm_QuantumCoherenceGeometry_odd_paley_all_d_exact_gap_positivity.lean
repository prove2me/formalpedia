-- Prove2me | Theorems.hex_50.hex_ea.Thm_QuantumCoherenceGeometry_odd_paley_all_d_exact_gap_positivity
-- name    : QuantumCoherenceGeometry.odd_paley_all_d_exact_gap_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:22:18.211151+00:00
-- url     : https://prove2.me/theorems/50ea824f-be85-5590-b3bc-520305b407f6
-- title:
--   Odd paley all d exact gap positivity: Theorem 17 (Thm 4.1b): Universal all-odd-d positivity of the Paley
-- statement:
--   Theorem 17 (Thm 4.1b): Universal all-odd-d positivity of the Paley
--       Seidel/tournament DIO/MIO-vs.-SIO distillation gap: for EVERY d >= 3,
--       (d - 1)/(2*d) > 1/(2*sqrt(d)) <=> (d - 1)^2 > d <=> d*(d - 3) + 1 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.odd_paley_all_d_exact_gap_positivity` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L342-L353

theorem QuantumCoherenceGeometry.odd_paley_all_d_exact_gap_positivity (d : Int) (hd : 3 ≤ d) :
    (d - 1) * (d - 1) - d = d * (d - 3) + 1 ∧
    d < (d - 1) * (d - 1) ∧
    d * d < (d - 1) * (d - 1) * d := by sorry
