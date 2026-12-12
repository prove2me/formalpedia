-- Prove2me | Theorems.hex_5c.hex_1f.Thm_NonAbelianSidonDichotomy_p4Eq_true_iff
-- name    : NonAbelianSidonDichotomy.p4Eq_true_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:21.676565+00:00
-- url     : https://prove2.me/theorems/5c1f7fa4-de5b-582b-b7c0-38a64109d49b
-- title:
--   P4 Eq true iff (ARR-2026-6FBAMYYPW39E3VW3)
-- statement:
--   Formalized theorem `NonAbelianSidonDichotomy.p4Eq_true_iff` from **Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Product-Sidon-Trivial Groups** (`ARR-2026-6FBAMYYPW39E3VW3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2543-L2554

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.p4Eq_true_iff (p q : Perm4) : p4Eq p q = true ↔ ∀ i : Fin 4, p i = q i := by sorry
