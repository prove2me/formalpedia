-- Prove2me | Theorems.hex_8f.hex_fb.Thm_AbelianRamsey_u0u_u1u_not_oneBalanced
-- name    : AbelianRamsey.u0u_u1u_not_oneBalanced
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:20:49.559801+00:00
-- url     : https://prove2.me/theorems/8ffbe0b5-e508-5ffa-98e3-be5570e95f91
-- title:
--   U0u u1u not one Balanced: **Theorem 3.3 (`{u0u, u1u}` Balance Obstruction Lemma):**
-- statement:
--   **Theorem 3.3 (`{u0u, u1u}` Balance Obstruction Lemma):**
--       If `u` contains both `false` (`0`) and `true` (`1`), then there exist two factors `x` of `u0u`
--       and `y` of `u1u` of the same length whose weights differ by `2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.u0u_u1u_not_oneBalanced` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L469-L621

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.u0u_u1u_not_oneBalanced (u : List Bool) (h0 : false ∈ u) (h1 : true ∈ u) :
    ∃ x y, IsFactor x (u ++ [false] ++ u) ∧ IsFactor y (u ++ [true] ++ u) ∧
      x.length = y.length ∧ (listWt y ≥ listWt x + 2 ∨ listWt x ≥ listWt y + 2) := by sorry
