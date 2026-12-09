-- Prove2me | Theorems.hex_78.hex_63.Thm_ProportionalBipartite_div_lt_of_lt_mul_constructive
-- name    : ProportionalBipartite.div_lt_of_lt_mul_constructive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:37:32.131948+00:00
-- url     : https://prove2.me/theorems/7863fcd4-5d66-54fc-9069-3e2e9a0bf35a
-- title:
--   Div lt of lt mul constructive: Constructive helper: if `a < k * b` then `a / k < b` (zero `Classical.choice`)
-- statement:
--   Constructive helper: if `a < k * b` then `a / k < b` (zero `Classical.choice`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.div_lt_of_lt_mul_constructive` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L24-L31

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.div_lt_of_lt_mul_constructive {a b k : Nat} (h : a < k * b) :
    a / k < b := by sorry
