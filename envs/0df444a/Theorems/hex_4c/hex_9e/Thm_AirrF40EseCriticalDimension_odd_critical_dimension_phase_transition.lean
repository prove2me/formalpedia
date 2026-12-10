-- Prove2me | Theorems.hex_4c.hex_9e.Thm_AirrF40EseCriticalDimension_odd_critical_dimension_phase_transition
-- name    : AirrF40EseCriticalDimension.odd_critical_dimension_phase_transition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:45:36.303681+00:00
-- url     : https://prove2.me/theorems/4c9e73e8-ec25-5ff7-8b42-3be263c238b6
-- title:
--   Odd critical dimension phase transition: Exact critical-dimension dichotomy for ODD chains `n = 2*m + 1` (`m >= 2`) with `mu1 = 1`:
-- statement:
--   Exact critical-dimension dichotomy for ODD chains `n = 2*m + 1` (`m >= 2`) with `mu1 = 1`:
--       exponent gap `2*(m - 1) - (m + 2) > 0 <-> m >= 5` (`n >= 11`), balanced at `m = 4` (`n = 9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF40EseCriticalDimension.odd_critical_dimension_phase_transition` from `src/lean/EseCriticalDimensionCore.lean` (`ARR-2026-1JTPGKD16582B8AG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains", AIRR.SCIENCE record ARR-2026-1JTPGKD16582B8AG, https://airr.science/papers/ARR-2026-1JTPGKD16582B8AG/ (DOI: 10.5281/zenodo.24731629) — src/lean/EseCriticalDimensionCore.lean#L89-L93

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem AirrF40EseCriticalDimension.odd_critical_dimension_phase_transition (m : Nat) (hm : m ≥ 2) :
    (2 * (m - 1) > m + 2 ↔ m ≥ 5) ∧ (2 * (m - 1) = m + 2 ↔ m = 4) := by sorry
