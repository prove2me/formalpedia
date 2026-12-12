-- Prove2me | Theorems.hex_bb.hex_99.Thm_NonTracialAsymmetricBsm_thm19_wf4_dipole_peak_thermal_brackets
-- name    : NonTracialAsymmetricBsm.thm19_wf4_dipole_peak_thermal_brackets
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:15:28.047262+00:00
-- url     : https://prove2.me/theorems/bb995cbb-0585-5ab0-a684-7a42332deaf2
-- title:
--   Thm19 wf4 dipole peak thermal brackets: Theorem 19 (Exact Thermal Phase Boundary Brackets at the Dipole Peak g = 27/10):
-- statement:
--   Theorem 19 (Exact Thermal Phase Boundary Brackets at the Dipole Peak g = 27/10):
--       For SQRT rates at g = 27/10:
--         - At z = 49/100 (u = 7/10, al = 27/7, be = 189/100): wf4VecDetHom > 0 (positive phase);
--         - At z = 48/100 -> u = 69/100 (z = 4761/10000, al = 270/69 = 90/23, be = 1863/1000): wf4VecDetHom < 0 (negative symmetry-broken phase);
--       For Glauber rates at g = 27/10 (al = 2g/(1+z), be = 2gz/(1+z)):
--         - At z = 48/100: wf4VecDetHom > 0;
--         - At z = 47/100: wf4VecDetHom < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm19_wf4_dipole_peak_thermal_brackets` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L414-L431

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm19_wf4_dipole_peak_thermal_brackets :
    -- SQRT g=27/10: u = 7/10 (z=0.49): al = 27/7, be = 189/100 -> common denom 700: alN=2700, beN=1323
    0 < wf4VecDetHom 2700 1323 700 ∧
    -- SQRT g=27/10: u = 69/100 (z=0.4761): al = 90/23, be = 1863/1000 -> common denom 23000: alN=90000, beN=42849
    wf4VecDetHom 90000 42849 23000 < 0 ∧
    -- Glauber g=27/10: z = 48/100 = 12/25 -> 1+z = 37/25, al = 135/37, be = 648/370 -> denom 185: alN=675, beN=324
    0 < wf4VecDetHom 675 324 185 ∧
    -- Glauber g=27/10: z = 47/100 -> 1+z = 147/100, al = 540/147 = 180/49, be = 2538/1470 = 423/245 -> denom 245: alN=900, beN=423
    wf4VecDetHom 900 423 245 < 0 := by sorry
