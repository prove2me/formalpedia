-- Prove2me | Theorems.hex_ce.hex_d7.Thm_C89cBilinearRefinement_thm_U_rank2_OR_degeneration
-- name    : C89cBilinearRefinement.thm_U_rank2_OR_degeneration
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:26:15.688503+00:00
-- url     : https://prove2.me/theorems/ced74561-d597-5313-9cbc-977ef96dc630
-- title:
--   Thm U rank2 OR degeneration: Theorem 4 (UNIVERSAL RANK-2 ELLIPTIC CUT DEGENERATION — ALL m >= 2):
-- statement:
--   Theorem 4 (UNIVERSAL RANK-2 ELLIPTIC CUT DEGENERATION — ALL m >= 2):
--       For every u in U_m = span(F_m ^ F_m), Q_m(u) = ell_1(u) || ell_2(u).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_U_rank2_OR_degeneration` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L175-L188

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_U_rank2_OR_degeneration (ps : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hU : inU ps zm2 = true) :
    Q_ell ps zm2 zm1 = (ell1 ps zm2 zm1 || ell2 ps zm2 zm1) := by sorry
