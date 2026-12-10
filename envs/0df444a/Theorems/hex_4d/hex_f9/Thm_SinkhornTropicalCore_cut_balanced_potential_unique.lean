-- Prove2me | Theorems.hex_4d.hex_f9.Thm_SinkhornTropicalCore_cut_balanced_potential_unique
-- name    : SinkhornTropicalCore.cut_balanced_potential_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:06:39.410087+00:00
-- url     : https://prove2.me/theorems/4df92e12-a4b4-5bd7-9fab-6696748ca6a5
-- title:
--   Cut balanced potential unique: Theorem 1 (Arbitrary-n Global Uniqueness of Cut-Balanced Tropical Potentials):
-- statement:
--   Theorem 1 (Arbitrary-n Global Uniqueness of Cut-Balanced Tropical Potentials):
--       If `f` and `g` are both cut-balanced for ANY `n × n` integer cost matrix `C`,
--       then `f - g` is constant across all `i, j : Fin n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.cut_balanced_potential_unique` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L71-L123

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.cut_balanced_potential_unique {n : Nat} (hn : 0 < n)
    (C : Fin n → Fin n → Int) (f g : Fin n → Int)
    (hf : IsCutBalanced C f) (hg : IsCutBalanced C g) :
    ∀ i j : Fin n, f i - g i = f j - g j := by sorry
