-- Prove2me | Theorems.hex_c0.hex_c3.Thm_QuantumMolecularMotors_T27_exact_peak_window_bracketed_324_325
-- name    : QuantumMolecularMotors.T27_exact_peak_window_bracketed_324_325
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:10:15.647579+00:00
-- url     : https://prove2.me/theorems/c0c37fa4-8fbf-574e-9f0a-5a4813b5d054
-- title:
--   T27 exact peak window bracketed 324 325
-- statement:
--   T27: Exact peak window 90*sqrt(5) - 198 lies strictly in (13/4 - 1/100, 13/4) = (3.24, 3.25): 90*sqrt(5) - 198 < 13/4 <=> 360*sqrt(5) < 805 <=> 360^2 * 5 = 648000 < 805^2 = 648025! 90*sqrt(5) - 198 > 324/100 <=> 9000*sqrt(5) > 20124 <=> 9000^2 * 5 > 20124^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T27_exact_peak_window_bracketed_324_325` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L331-L333

theorem QuantumMolecularMotors.T27_exact_peak_window_bracketed_324_325 :
    360 * 360 * 5 < 805 * 805 ∧ 9000 * 9000 * 5 > 20124 * 20124 := by sorry
