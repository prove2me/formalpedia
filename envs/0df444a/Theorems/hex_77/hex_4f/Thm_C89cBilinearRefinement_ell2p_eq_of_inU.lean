-- Prove2me | Theorems.hex_77.hex_4f.Thm_C89cBilinearRefinement_ell2p_eq_of_inU
-- name    : C89cBilinearRefinement.ell2p_eq_of_inU
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:22:13.713289+00:00
-- url     : https://prove2.me/theorems/774fb379-8255-58c9-bd50-115ed767b13e
-- title:
--   Ell2p eq of in U (ARR-2026-017CHMFJMS9YM9BG)
-- statement:
--   Formalized theorem `C89cBilinearRefinement.ell2p_eq_of_inU` from **Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)** (`ARR-2026-017CHMFJMS9YM9BG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L211-L218

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.ell2p_eq_of_inU (a0 b0 : Bool) (rest : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hU : inU ((a0, b0) :: rest) zm2 = true) :
    ell2p ((a0, b0) :: rest) zm2 zm1 = xor zm2 (ell2 ((a0, b0) :: rest) zm2 zm1) := by sorry
