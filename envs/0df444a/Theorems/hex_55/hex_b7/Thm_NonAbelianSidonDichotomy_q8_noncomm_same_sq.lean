-- Prove2me | Theorems.hex_55.hex_b7.Thm_NonAbelianSidonDichotomy_q8_noncomm_same_sq
-- name    : NonAbelianSidonDichotomy.q8_noncomm_same_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:02.177225+00:00
-- url     : https://prove2.me/theorems/55b72461-d2af-5f4f-9455-6a5ab5efb525
-- title:
--   Q8 noncomm same sq (ARR-2026-6FBAMYYPW39E3VW3)
-- statement:
--   Formalized theorem `NonAbelianSidonDichotomy.q8_noncomm_same_sq` from **Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Product-Sidon-Trivial Groups** (`ARR-2026-6FBAMYYPW39E3VW3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2434-L2436

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.q8_noncomm_same_sq :
    ∀ q1 q2 : Fin 8, q8Ops.mul q1 q2 ≠ q8Ops.mul q2 q1 → q8Ops.mul q1 q1 = q8Ops.mul q2 q2 := by sorry
