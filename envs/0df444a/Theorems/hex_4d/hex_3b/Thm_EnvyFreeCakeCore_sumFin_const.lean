-- Prove2me | Theorems.hex_4d.hex_3b.Thm_EnvyFreeCakeCore_sumFin_const
-- name    : EnvyFreeCakeCore.sumFin_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T09:07:17.493186+00:00
-- url     : https://prove2.me/theorems/4d3bcff8-cf55-5c93-a922-6e814d6f7e4e
-- title:
--   Sum Fin const (ARR-2026-1MTAKEP0F086AS8D)
-- statement:
--   Formalized theorem `EnvyFreeCakeCore.sumFin_const` from **Certified Verification of Envy-Free Cake-Cutting for Five Agents** (`ARR-2026-1MTAKEP0F086AS8D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EnvyFreeCakeCore.lean` (`ARR-2026-1MTAKEP0F086AS8D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Envy-Free Cake-Cutting for Five Agents", AIRR.SCIENCE record ARR-2026-1MTAKEP0F086AS8D, https://airr.science/papers/ARR-2026-1MTAKEP0F086AS8D/ (DOI: 10.5281/zenodo.24651619) â€” lean/EnvyFreeCakeCore.lean#L92-L101

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem EnvyFreeCakeCore.sumFin_const (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by sorry
