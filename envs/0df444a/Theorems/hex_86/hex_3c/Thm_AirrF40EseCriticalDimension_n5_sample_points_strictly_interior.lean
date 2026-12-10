-- Prove2me | Theorems.hex_86.hex_3c.Thm_AirrF40EseCriticalDimension_n5_sample_points_strictly_interior
-- name    : AirrF40EseCriticalDimension.n5_sample_points_strictly_interior
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:44:57.469213+00:00
-- url     : https://prove2.me/theorems/863cceb4-1f4f-53bf-92ed-63bbb2938c69
-- title:
--   N5 sample points strictly interior: For `n = 5` with `mu1` odd and `mu1 >= 3`, the `(mu1 - 1) / 2` sample points
-- statement:
--   For `n = 5` with `mu1` odd and `mu1 >= 3`, the `(mu1 - 1) / 2` sample points
--       `t_r = (2*r - 1)*pi / mu1` (`1 <= r <= (mu1 - 1)/2`) satisfy `0 < 2*r - 1 < mu1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF40EseCriticalDimension.n5_sample_points_strictly_interior` from `src/lean/EseCriticalDimensionCore.lean` (`ARR-2026-1JTPGKD16582B8AG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains", AIRR.SCIENCE record ARR-2026-1JTPGKD16582B8AG, https://airr.science/papers/ARR-2026-1JTPGKD16582B8AG/ (DOI: 10.5281/zenodo.24731629) — src/lean/EseCriticalDimensionCore.lean#L44-L49

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem AirrF40EseCriticalDimension.n5_sample_points_strictly_interior (mu1 r : Nat)
    (hodd : mu1 % 2 = 1) (h3 : mu1 ≥ 3) (hr1 : r ≥ 1) (hrmax : 2 * r ≤ mu1 - 1) :
    0 < 2 * r - 1 ∧ 2 * r - 1 < mu1 := by sorry
