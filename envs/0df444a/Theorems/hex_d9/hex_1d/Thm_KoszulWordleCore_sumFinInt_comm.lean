-- Prove2me | Theorems.hex_d9.hex_1d.Thm_KoszulWordleCore_sumFinInt_comm
-- name    : KoszulWordleCore.sumFinInt_comm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:08:53.940205+00:00
-- url     : https://prove2.me/theorems/d91d5430-994d-5284-a5c1-58f2650b4f59
-- title:
--   Sum Fin Int comm (ARR-2026-0AP007VWQM9T0879)
-- statement:
--   Formalized theorem `KoszulWordleCore.sumFinInt_comm` from **Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates** (`ARR-2026-0AP007VWQM9T0879`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KoszulWordleCore.lean` (`ARR-2026-0AP007VWQM9T0879`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates", AIRR.SCIENCE record ARR-2026-0AP007VWQM9T0879, https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/ (DOI: 10.5281/zenodo.24648894) â€” lean/KoszulWordleCore.lean#L184-L196

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem KoszulWordleCore.sumFinInt_comm {m k : Nat} (M : Fin m → Fin k → Int) :
    sumFinInt (fun i => sumFinInt (fun j => M i j)) =
      sumFinInt (fun j => sumFinInt (fun i => M i j)) := by sorry
