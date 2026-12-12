-- Prove2me | Theorems.hex_cf.hex_5d.Thm_NonTracialAsymmetricBsm_thm28_chiral_c4_strict_monotonicity
-- name    : NonTracialAsymmetricBsm.thm28_chiral_c4_strict_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:17:25.297111+00:00
-- url     : https://prove2.me/theorems/cf5dcbac-680b-5de8-b0b0-6ae4100c5609
-- title:
--   Thm28 chiral c4 strict monotonicity: Theorem 28 (Strict Monotonicity of Chiral Cycle C_4(p, 1-p) on s = pq in (0, 1/4]):
-- statement:
--   Theorem 28 (Strict Monotonicity of Chiral Cycle C_4(p, 1-p) on s = pq in (0, 1/4]):
--       For s = u/D (0 < 4*u <= D), implicit differentiation gives (1-2s)*dG_4/ds = 8*(2s(1-s) - lam).
--       Since G_4(s, 2s(1-s)) = -2*s*(1-2s)*(1 - 5s + 16s^2 - 8s^3) < 0 whenever
--       D^3 - 5*u*D^2 + 16*u^2*D - 8*u^3 > 0, we have lam_min(s) < 2s(1-s) < lam_max(s),
--       proving lam_min'(s) > 0 strictly for all s in (0, 1/4]!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm28_chiral_c4_strict_monotonicity` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L707-L724

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm28_chiral_c4_strict_monotonicity (D u : Int) (hu : 0 < u) (h4u : 4 * u ≤ D) :
    0 < D ^ 3 - 5 * u * D ^ 2 + 16 * u ^ 2 * D - 8 * u ^ 3 := by sorry
