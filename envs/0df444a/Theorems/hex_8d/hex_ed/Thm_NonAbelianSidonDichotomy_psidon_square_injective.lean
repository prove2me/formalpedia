-- Prove2me | Theorems.hex_8d.hex_ed.Thm_NonAbelianSidonDichotomy_psidon_square_injective
-- name    : NonAbelianSidonDichotomy.psidon_square_injective
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:43:45.241598+00:00
-- url     : https://prove2.me/theorems/8ded50c4-105f-5da5-810a-7a7fe0f018fd
-- title:
--   Psidon square injective: Theorem 5 (0 axioms): Universal Square-Fiber Injectivity for P-Sidon Sets (Theorem 2.1(3))
-- statement:
--   Theorem 5 (0 axioms): Universal Square-Fiber Injectivity for P-Sidon Sets (Theorem 2.1(3)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.psidon_square_injective` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L912-L918

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.psidon_square_injective {G : Type} (Gops : GroupOps G) (A : G → Prop)
    (hP : IsPSidon Gops A) (a b : G) (ha : A a) (hb : A b)
    (hsq : Gops.mul a a = Gops.mul b b) : a = b := by sorry
