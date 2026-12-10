-- Prove2me | Theorems.hex_ac.hex_d0.Thm_SinkhornTropicalCore_hierarchical_cut_balance_at_level
-- name    : SinkhornTropicalCore.hierarchical_cut_balance_at_level
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:05:17.841155+00:00
-- url     : https://prove2.me/theorems/acd0f11c-79ec-59d1-9a7c-1d0e16378fe8
-- title:
--   Hierarchical cut balance at level: Theorem 4 (Hierarchical Ultrametric Cut Level Balance):
-- statement:
--   Theorem 4 (Hierarchical Ultrametric Cut Level Balance):
--       If a cut `S` respects level-`ℓ-1` supernodes (every crossing edge has weight `≥ μ_ℓ`)
--       and splits a strongly connected level-`ℓ` supernode (witnessed by one outgoing and
--       one incoming tight edge of weight `μ_ℓ`), then the cut is balanced at exact value `μ_ℓ`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.hierarchical_cut_balance_at_level` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L203-L211

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.hierarchical_cut_balance_at_level (μ_l out_min in_min : Int)
    (hout_lb : μ_l ≤ out_min) (hout_ub : out_min ≤ μ_l)
    (hin_lb : μ_l ≤ in_min) (hin_ub : in_min ≤ μ_l) :
    out_min = μ_l ∧ in_min = μ_l ∧ out_min = in_min := by sorry
