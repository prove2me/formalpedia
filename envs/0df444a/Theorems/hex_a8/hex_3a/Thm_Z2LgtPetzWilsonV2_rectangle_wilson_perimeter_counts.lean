-- Prove2me | Theorems.hex_a8.hex_3a.Thm_Z2LgtPetzWilsonV2_rectangle_wilson_perimeter_counts
-- name    : Z2LgtPetzWilsonV2.rectangle_wilson_perimeter_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:19:43.306901+00:00
-- url     : https://prove2.me/theorems/a83ae357-4863-5139-ac78-0c66fad80787
-- title:
--   Rectangle wilson perimeter counts: T6: Exact interior cancellation for any R x T rectangle (R >= 1, T >= 1):
-- statement:
--   T6: Exact interior cancellation for any R x T rectangle (R >= 1, T >= 1):
--       exact excited perimeter counts are 2R horizontal and 2T vertical links.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.rectangle_wilson_perimeter_counts` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L78-L99

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.rectangle_wilson_perimeter_counts (R T : Nat) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    rectPerimeterH R T = 2 * R ∧ rectPerimeterV R T = 2 * T := by sorry
