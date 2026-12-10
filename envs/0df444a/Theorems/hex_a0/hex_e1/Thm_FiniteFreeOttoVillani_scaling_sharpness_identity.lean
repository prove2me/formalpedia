-- Prove2me | Theorems.hex_a0.hex_e1.Thm_FiniteFreeOttoVillani_scaling_sharpness_identity
-- name    : FiniteFreeOttoVillani.scaling_sharpness_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:53.581602+00:00
-- url     : https://prove2.me/theorems/a0e19203-e46e-543e-80d4-8063152d04f7
-- title:
--   Scaling sharpness identity: (24) Exact scaling sharpness witness (R -> infinity) for both Hermite and Laguerre:
-- statement:
--   (24) Exact scaling sharpness witness (R -> infinity) for both Hermite and Laguerre:
--       under y = R * y*, the quadratic term dominates by R^2 while W_2^2 = (R - 1)^2 ||y*||^2,
--       satisfying R^2 - (R - 1)^2 = 2R - 1 and lim_{R->inf} R^2 / (R - 1)^2 = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.scaling_sharpness_identity` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L358-L367

theorem FiniteFreeOttoVillani.scaling_sharpness_identity (R : Int) (hR : 2 ≤ R) :
    R * R - (R - 1) * (R - 1) = 2 * R - 1 ∧ 0 < (R - 1) * (R - 1) := by sorry
