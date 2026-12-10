-- Prove2me | Theorems.hex_80.hex_c6.Thm_AirrF40EseCriticalDimension_n4_weight_dominance
-- name    : AirrF40EseCriticalDimension.n4_weight_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:44:35.61588+00:00
-- url     : https://prove2.me/theorems/80c6a42b-427e-5eb8-a2d3-f660a70a5546
-- title:
--   N4 weight dominance: For `n = 4` with `0 < nu1 < nu2`, `|P'(nu1)| = 2*nu1*(nu2^2 - nu1^2)` and
-- statement:
--   For `n = 4` with `0 < nu1 < nu2`, `|P'(nu1)| = 2*nu1*(nu2^2 - nu1^2)` and
--       `|P'(nu2)| = 2*nu2*(nu2^2 - nu1^2)`, so `w1 * nu1 = w2 * nu2` and strictly `w1 > w2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF40EseCriticalDimension.n4_weight_dominance` from `src/lean/EseCriticalDimensionCore.lean` (`ARR-2026-1JTPGKD16582B8AG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains", AIRR.SCIENCE record ARR-2026-1JTPGKD16582B8AG, https://airr.science/papers/ARR-2026-1JTPGKD16582B8AG/ (DOI: 10.5281/zenodo.24731629) — src/lean/EseCriticalDimensionCore.lean#L29-L35

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem AirrF40EseCriticalDimension.n4_weight_dominance (nu1 nu2 : Nat) (hlt : nu1 < nu2) :
    nu2 * (nu2 * nu2 - nu1 * nu1) > nu1 * (nu2 * nu2 - nu1 * nu1) := by sorry
