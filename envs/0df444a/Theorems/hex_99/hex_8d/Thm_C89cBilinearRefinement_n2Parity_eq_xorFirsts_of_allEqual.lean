-- Prove2me | Theorems.hex_99.hex_8d.Thm_C89cBilinearRefinement_n2Parity_eq_xorFirsts_of_allEqual
-- name    : C89cBilinearRefinement.n2Parity_eq_xorFirsts_of_allEqual
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:21:13.077434+00:00
-- url     : https://prove2.me/theorems/998dfd40-a419-5ba2-86a1-1e57aa5a37fe
-- title:
--   N2 Parity eq xor Firsts of all Equal (ARR-2026-017CHMFJMS9YM9BG)
-- statement:
--   Formalized theorem `C89cBilinearRefinement.n2Parity_eq_xorFirsts_of_allEqual` from **Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)** (`ARR-2026-017CHMFJMS9YM9BG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L89-L97

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.n2Parity_eq_xorFirsts_of_allEqual :
    ∀ ps : List (Bool × Bool), allEqual ps = true → n2Parity ps = xorFirsts ps := by sorry
