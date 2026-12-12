-- Prove2me | Theorems.hex_ba.hex_f7.Thm_NonTracialAsymmetricBsm_thm14_chiral_c4_quadratic_collapse
-- name    : NonTracialAsymmetricBsm.thm14_chiral_c4_quadratic_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:16:38.113202+00:00
-- url     : https://prove2.me/theorems/baf7f511-c5d0-5117-9ace-d9c60697247b
-- title:
--   Thm14 chiral c4 quadratic collapse: Theorem 14 (Chiral Cycle C_4(p, 1-p): Exact Matrix Trace/Det, Positivity, and Quadratic Collapse):
-- statement:
--   Theorem 14 (Chiral Cycle C_4(p, 1-p): Exact Matrix Trace/Det, Positivity, and Quadratic Collapse):
--       With s = pq = u/D (0 < 4*u <= D):
--       tr = (D + 6*u)/(4*(D - 2*u)) > 0, det = 2*u^2 / (D*(D - 2*u)) > 0,
--       and at p = 1/2 (4*u = D), lambda_min = 1/4, while for 4*u < D:
--       f(1/4) cleared by 16*D*(D - 2*u) equals -8*u*(D - 4*u) < 0 (strict decay below 1/4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm14_chiral_c4_quadratic_collapse` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L305-L327

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm14_chiral_c4_quadratic_collapse (D u : Int) (hu : 0 < u) (h4u : 4 * u ≤ D) :
    0 < D + 6 * u ∧ 0 < D - 2 * u ∧ 0 < 2 * (u * u) ∧
    -- Discriminant numerator: (D+6u)^2*D - 128*u^2*(D-2u) > 0!
    0 < (D + 6 * u) * (D + 6 * u) * D - 128 * u * u * (D - 2 * u) ∧
    -- f(1/4) cleared by 16*D*(D-2u): D*(D-2u) - D*(D+6u) + 32*u^2 = -8*u*(D - 4*u) <= 0!
    D * (D - 2 * u) - D * (D + 6 * u) + 32 * u * u = -8 * u * (D - 4 * u) := by sorry
