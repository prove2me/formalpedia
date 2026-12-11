-- Prove2me | Theorems.hex_90.hex_e1.Thm_QuantumChemotaxis_T02_anti_enaqt_global_min
-- name    : QuantumChemotaxis.T02_anti_enaqt_global_min
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T06:57:19.982129+00:00
-- url     : https://prove2.me/theorems/90e1b5cc-e5b7-5ade-8987-ebf0b75b23d7
-- title:
--   T02 anti enaqt global min: T02: Global r=0 Anti-ENAQT minimum bound: for y >= 0, Q(0, A, d, y) >= Q(0, d, d, y)
-- statement:
--   T02: Global r=0 Anti-ENAQT minimum bound: for y >= 0, Q(0, A, d, y) >= Q(0, d, d, y).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChemotaxis.T02_anti_enaqt_global_min` from `lean/QuantumChemotaxis.lean` (`ARR-2026-013SZCYP3H84WADN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Cellular Chemotaxis: Saturation-Invariant Quantum Sensing, Irreducible Classical-Reset Breaking, and Dephasing-Induced Metrological Adva", AIRR.SCIENCE record ARR-2026-013SZCYP3H84WADN, https://airr.science/papers/ARR-2026-013SZCYP3H84WADN/ — lean/QuantumChemotaxis.lean#L69-L74

theorem QuantumChemotaxis.T02_anti_enaqt_global_min (A d y : Int) (hy : 0 ≤ y) :
    2 * d * (A * A + A * y + d * d) ≤ (A * A + d * d) * (2 * d + y) := by sorry
