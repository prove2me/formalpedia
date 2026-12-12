-- Prove2me | Theorems.hex_66.hex_66.Thm_AbelianRamsey_christoffel_avoids_abPower
-- name    : AbelianRamsey.christoffel_avoids_abPower
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:20:55.533228+00:00
-- url     : https://prove2.me/theorems/6666a474-11cb-5b3d-a08f-141b2959d4dc
-- title:
--   Christoffel avoids ab Power: **Theorem 3.3 (Lower Bound):** For every `r ≥ 2`, `1 ≤ p < r` with `gcd(p, r) = 1`,
-- statement:
--   **Theorem 3.3 (Lower Bound):** For every `r ≥ 2`, `1 ≤ p < r` with `gcd(p, r) = 1`,
--       and every phase `c`, the length-`(r^2 - 1)` Christoffel factor avoids all abelian `r`-powers.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.christoffel_avoids_abPower` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L712-L758

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.christoffel_avoids_abPower (r p c : Nat) (hr : 2 ≤ r) (_hp1 : 1 ≤ p) (hpr : p < r)
    (hgcd : Nat.gcd p r = 1) :
    ¬ HasAbPower (christoffelS r p c) (r * r - 1) r := by sorry
