-- Prove2me | Theorems.hex_8b.hex_65.Thm_SinkhornTropicalCore_closed_cycle_cost_invariant
-- name    : SinkhornTropicalCore.closed_cycle_cost_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:06:44.97591+00:00
-- url     : https://prove2.me/theorems/8b654985-2e8c-5b87-8f6e-352b7d4cbf63
-- title:
--   Closed cycle cost invariant (ARR-2026-15YWB6H0GB91CR4Z)
-- statement:
--   Formalized theorem `SinkhornTropicalCore.closed_cycle_cost_invariant` from **Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport** (`ARR-2026-15YWB6H0GB91CR4Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L158-L164

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.closed_cycle_cost_invariant {n : Nat} (C : Fin n → Fin n → Int)
    (f : Fin n → Int) (u : Fin n) (mid : List (Fin n)) :
    walkCost (fun a b => reducedCost C f a b) (u :: (mid ++ [u])) =
    walkCost C (u :: (mid ++ [u])) := by sorry
