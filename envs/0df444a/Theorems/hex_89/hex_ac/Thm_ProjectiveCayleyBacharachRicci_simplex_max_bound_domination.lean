-- Prove2me | Theorems.hex_89.hex_ac.Thm_ProjectiveCayleyBacharachRicci_simplex_max_bound_domination
-- name    : ProjectiveCayleyBacharachRicci.simplex_max_bound_domination
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:02:00.696563+00:00
-- url     : https://prove2.me/theorems/89acfdda-2e73-57de-95af-d67f3a228a58
-- title:
--   Simplex max bound domination: Theorem 18 (Positivity & Domination of Combined Lower Bound `max(k_simp, k_para)`):
-- statement:
--   Theorem 18 (Positivity & Domination of Combined Lower Bound `max(k_simp, k_para)`):
--       Verifies positivity and domination of `max` over two positive integer bounds.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.simplex_max_bound_domination` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L268-L272

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.simplex_max_bound_domination (k_simp k_para : Int) (hs : 0 < k_simp) (hp : 0 < k_para) :
    0 < max k_simp k_para ∧ k_simp ≤ max k_simp k_para ∧ k_para ≤ max k_simp k_para := by sorry
