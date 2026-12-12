-- Prove2me | Theorems.hex_a8.hex_c6.Thm_DegenerateFlexibleColoring_T04_exact_discrete_beats_adak_thm2_and_thm3
-- name    : DegenerateFlexibleColoring.T04_exact_discrete_beats_adak_thm2_and_thm3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:44:13.930577+00:00
-- url     : https://prove2.me/theorems/a8c6272e-9e9e-51de-b494-34f98f1e24b8
-- title:
--   T04 exact discrete beats adak thm2 and thm3: T04: Exact Certification Beating Adak et al. Theorem 2 (2d) and Theorem 3 (floor((d+2)(2-1/e)))
-- statement:
--   T04: Exact Certification Beating Adak et al. Theorem 2 (2d) and Theorem 3 (floor((d+2)(2-1/e)))
--       Starting at d = 8 (k = 15 < 16!) and Across d in {8, 10, 11, 13, 14, 16, 17, 19}!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DegenerateFlexibleColoring.T04_exact_discrete_beats_adak_thm2_and_thm3` from `src/lean/DegenerateFlexibleColoringCert.lean` (`ARR-2026-2D22NKE9TE90NT7R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharpened Discrete Min-Cut Recurrences, Conflict-Chromatic Omega(1/d^2) Flexibility, and Universal Mutual-Exclusion Gadgets for d-Degenerate List Coloring", AIRR.SCIENCE record ARR-2026-2D22NKE9TE90NT7R, https://airr.science/papers/ARR-2026-2D22NKE9TE90NT7R/ (DOI: 10.5281/zenodo.24641984) — src/lean/DegenerateFlexibleColoringCert.lean#L62-L73

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem DegenerateFlexibleColoring.T04_exact_discrete_beats_adak_thm2_and_thm3 :
    sharpMinCutAllS 8 15 3 = true ∧
    sharpMinCutAllS 10 18 5 = true ∧
    sharpMinCutAllS 11 20 4 = true ∧
    sharpMinCutAllS 13 23 5 = true ∧
    sharpMinCutAllS 14 25 5 = true ∧
    sharpMinCutAllS 16 28 6 = true ∧
    sharpMinCutAllS 17 30 5 = true ∧
    sharpMinCutAllS 19 33 7 = true := by sorry
