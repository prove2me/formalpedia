-- Prove2me | Theorems.hex_d7.hex_0b.Thm_AbelianRamsey_sum_blocks_eq_span
-- name    : AbelianRamsey.sum_blocks_eq_span
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:20:01.387732+00:00
-- url     : https://prove2.me/theorems/d70b4ef1-44ab-55fb-babf-90fb9a157b68
-- title:
--   Sum blocks eq span (ARR-2026-13X6JRZ7N49RGA7E)
-- statement:
--   Formalized theorem `AbelianRamsey.sum_blocks_eq_span` from **Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime Cubic Separation** (`ARR-2026-13X6JRZ7N49RGA7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L50-L69

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.sum_blocks_eq_span {S : Nat → Nat} (hS : IsBinaryPrefix S) (i m : Nat) :
    ∀ k, (List.range k).foldl (fun acc j => acc + blockWt S (i + j * m) m) 0 =
      S (i + k * m) - S i := by sorry
