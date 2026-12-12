-- Prove2me | Theorems.hex_c0.hex_47.Thm_NonAbelianSidonDichotomy_q8_sidon_dichotomy_certified
-- name    : NonAbelianSidonDichotomy.q8_sidon_dichotomy_certified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:09.702403+00:00
-- url     : https://prove2.me/theorems/c0478001-e6ff-50ee-86ac-830a8cc1c4d5
-- title:
--   Q8 sidon dichotomy certified: Theorem 22: In-Kernel Certification of Q_8 Sidon Dichotomy over `q8Ops : GroupOps (Fin 8)`
-- statement:
--   Theorem 22: In-Kernel Certification of Q_8 Sidon Dichotomy over `q8Ops : GroupOps (Fin 8)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.q8_sidon_dichotomy_certified` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2455-L2461

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.q8_sidon_dichotomy_certified :
    IsLSidon q8Ops (fun a : Fin 8 => a.val = 0 ∨ a.val = 2 ∨ a.val = 4) ∧
    (∀ x : Fin 8, q8Ops.mul x x = ⟨0, by decide⟩ ∨ q8Ops.mul x x = ⟨1, by decide⟩) ∧
    (∀ x y : Fin 8, q8Ops.mul x y ≠ q8Ops.mul y x → q8Ops.mul x x = q8Ops.mul y y) := by sorry
