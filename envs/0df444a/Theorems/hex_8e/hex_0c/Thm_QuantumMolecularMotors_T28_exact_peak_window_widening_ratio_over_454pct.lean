-- Prove2me | Theorems.hex_8e.hex_0c.Thm_QuantumMolecularMotors_T28_exact_peak_window_widening_ratio_over_454pct
-- name    : QuantumMolecularMotors.T28_exact_peak_window_widening_ratio_over_454pct
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:10:21.221101+00:00
-- url     : https://prove2.me/theorems/8e0c04f2-9a80-54e0-b983-ba1ae410f384
-- title:
--   T28 exact peak window widening ratio over 454pct
-- statement:
--   T28: Exact peak window exceeds 4.54x zero-dephasing window 5/7! 90*sqrt(5) - 198 > (454/100)*(5/7) = 2270/700 <=> 63000*sqrt(5) > 140870 <=> 6300^2 * 5 > 14087^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMolecularMotors.T28_exact_peak_window_widening_ratio_over_454pct` from `lean/QuantumMolecularMotors.lean` (`ARR-2026-4899RBAM2J9CPTJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Molecular Motors: Load-Assisted Acceleration, Sub-to-Super-Poissonian Bunching Transitions, and Dephasing-Widened Pietzonka-Seifert Brea", AIRR.SCIENCE record ARR-2026-4899RBAM2J9CPTJD, https://airr.science/papers/ARR-2026-4899RBAM2J9CPTJD/ — lean/QuantumMolecularMotors.lean#L337-L340

theorem QuantumMolecularMotors.T28_exact_peak_window_widening_ratio_over_454pct :
    6300 * 6300 * 5 > 14087 * 14087 ∧
    49 * 100 < 16 * 324 := by sorry
