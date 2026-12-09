-- Prove2me | Theorems.hex_60.hex_8d.Thm_KoszulWordleCore_eulerian_succ_succ
-- name    : KoszulWordleCore.eulerian_succ_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:08:16.675758+00:00
-- url     : https://prove2.me/theorems/608d61cd-6f95-5890-bb9c-376e829d3219
-- title:
--   Eulerian succ succ (ARR-2026-0AP007VWQM9T0879)
-- statement:
--   Formalized theorem `KoszulWordleCore.eulerian_succ_succ` from **Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates** (`ARR-2026-0AP007VWQM9T0879`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KoszulWordleCore.lean` (`ARR-2026-0AP007VWQM9T0879`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates", AIRR.SCIENCE record ARR-2026-0AP007VWQM9T0879, https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/ (DOI: 10.5281/zenodo.24648894) â€” lean/KoszulWordleCore.lean#L105-L109

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem KoszulWordleCore.eulerian_succ_succ (n k : Nat) (h : k + 1 ≤ n) :
    eulerian (n + 1) (k + 1) = (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k := by sorry
