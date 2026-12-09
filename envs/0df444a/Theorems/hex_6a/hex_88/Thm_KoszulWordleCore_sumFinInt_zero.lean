-- Prove2me | Theorems.hex_6a.hex_88.Thm_KoszulWordleCore_sumFinInt_zero
-- name    : KoszulWordleCore.sumFinInt_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:08:42.394796+00:00
-- url     : https://prove2.me/theorems/6a885203-aa7f-51f5-9680-ea45ab2578b9
-- title:
--   Sum Fin Int zero (ARR-2026-0AP007VWQM9T0879)
-- statement:
--   Formalized theorem `KoszulWordleCore.sumFinInt_zero` from **Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates** (`ARR-2026-0AP007VWQM9T0879`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KoszulWordleCore.lean` (`ARR-2026-0AP007VWQM9T0879`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates", AIRR.SCIENCE record ARR-2026-0AP007VWQM9T0879, https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/ (DOI: 10.5281/zenodo.24648894) â€” lean/KoszulWordleCore.lean#L179-L182

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem KoszulWordleCore.sumFinInt_zero {m : Nat} (f : Fin m → Int) (h : ∀ i, f i = 0) : sumFinInt f = 0 := by sorry
