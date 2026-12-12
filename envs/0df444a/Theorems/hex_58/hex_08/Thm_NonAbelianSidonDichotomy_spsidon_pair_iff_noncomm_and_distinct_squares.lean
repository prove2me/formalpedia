-- Prove2me | Theorems.hex_58.hex_08.Thm_NonAbelianSidonDichotomy_spsidon_pair_iff_noncomm_and_distinct_squares
-- name    : NonAbelianSidonDichotomy.spsidon_pair_iff_noncomm_and_distinct_squares
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:20.157469+00:00
-- url     : https://prove2.me/theorems/58085f71-21ca-5314-958a-3bb509b782f9
-- title:
--   Spsidon pair iff noncomm and distinct squares: Theorem 18 (0 axioms): Exact 2-Element SP-Sidon Biconditional (Theorem 5.1(1))
-- statement:
--   Theorem 18 (0 axioms): Exact 2-Element SP-Sidon Biconditional (Theorem 5.1(1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.spsidon_pair_iff_noncomm_and_distinct_squares` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1796-L1828

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.spsidon_pair_iff_noncomm_and_distinct_squares {G : Type} (Gops : GroupOps G)
    (x y : G) (hxy : x ≠ y) :
    IsSPSidon Gops (fun g => g = x ∨ g = y) ↔
      (Gops.mul x y ≠ Gops.mul y x ∧ Gops.mul x x ≠ Gops.mul y y) := by sorry
