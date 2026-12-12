-- Prove2me | Theorems.hex_a1.hex_f8.Thm_C89cBilinearRefinement_xorFirsts_xorPairs
-- name    : C89cBilinearRefinement.xorFirsts_xorPairs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:22:01.755939+00:00
-- url     : https://prove2.me/theorems/a1f84731-35b7-5d7e-a29d-de60dbb68fac
-- title:
--   Xor Firsts xor Pairs (ARR-2026-017CHMFJMS9YM9BG)
-- statement:
--   Formalized theorem `C89cBilinearRefinement.xorFirsts_xorPairs` from **Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)** (`ARR-2026-017CHMFJMS9YM9BG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L190-L197

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.xorFirsts_xorPairs :
    ∀ (ps1 ps2 : List (Bool × Bool)),
      ps1.length = ps2.length →
      xorFirsts (xorPairs ps1 ps2) = xor (xorFirsts ps1) (xorFirsts ps2) := by sorry
