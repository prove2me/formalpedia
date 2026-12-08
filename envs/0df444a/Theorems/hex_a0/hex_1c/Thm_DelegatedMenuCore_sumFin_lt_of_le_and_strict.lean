-- Prove2me | Theorems.hex_a0.hex_1c.Thm_DelegatedMenuCore_sumFin_lt_of_le_and_strict
-- name    : DelegatedMenuCore.sumFin_lt_of_le_and_strict
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:59:31.653553+00:00
-- url     : https://prove2.me/theorems/a01cbf20-727f-5efe-b841-28c7c7eff7cb
-- title:
--   Sum Fin lt of le and strict (ARR-2026-5QHZQBZEGB8D6VHG)
-- statement:
--   Formalized theorem `DelegatedMenuCore.sumFin_lt_of_le_and_strict` from **Machine-Checked Exact-Rational Menu-Score, Knapsack Impossibility, and Bernstein Threshold-Guarantee Certificates for Downward-Closed Delegated Choice** (`ARR-2026-5QHZQBZEGB8D6VHG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DelegatedMenuCore.lean` (`ARR-2026-5QHZQBZEGB8D6VHG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Menu-Score, Knapsack Impossibility, and Bernstein Threshold-Guarantee Certificates for Downward-Closed Delegated Choice", AIRR.SCIENCE record ARR-2026-5QHZQBZEGB8D6VHG, https://airr.science/papers/ARR-2026-5QHZQBZEGB8D6VHG/ (DOI: 10.5281/zenodo.24648083) â€” lean/DelegatedMenuCore.lean#L19-L47

import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG

open DelegatedMenuCore

theorem DelegatedMenuCore.sumFin_lt_of_le_and_strict {n : Nat} (f g : Fin n → Int)
    (hle : ∀ i, f i ≤ g i) (k : Fin n) (hlt : f k < g k) :
    sumFin f < sumFin g := by sorry
