-- Prove2me | Theorems.hex_9b.hex_3e.Thm_PvsNP_nine_bit_rectangular_guard_not_additive
-- name    : PvsNP.nine_bit_rectangular_guard_not_additive
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:47:12.971877+00:00
-- url     : https://prove2.me/theorems/9b3e9a03-aa0e-5a5a-a7ee-0c1693071cc2
-- title:
--   A nine-bit Boolean guard rectangular on every cut with no separable additive presentation
-- statement:
--   There is an explicit five-element relation on nine Boolean coordinates that completes the fourth corner for every bipartition, while no conjunction of equations with arbitrary unary coordinate labels in an abelian group defines it.
-- source:
--   An explicit finite Boolean code and its integer one-hot additive closure.

import Mathlib

open scoped BigOperators

theorem PvsNP.nine_bit_rectangular_guard_not_additive {G T : Type} [AddCommGroup G] (labels : T → Fin 9 → Bool → G) (targets : T → G) :
    let code : Fin 5 → Fin 9 → Bool :=
      ![![true, false, false, true, false, true, false, true, false],
        ![false, true, false, false, true, true, false, false, true],
        ![false, false, true, false, false, false, true, true, true],
        ![false, false, false, true, true, true, true, true, true],
        ![false, false, false, false, false, false, false, false, false]]
    let allowed := fun x : Fin 9 → Bool => ∃ i : Fin 5, code i = x
    (∀ (split first middle last : Fin 9 → Bool),
        allowed first → allowed middle → allowed last →
        (∀ i, split i = true → middle i = first i) →
        (∀ i, split i = false → middle i = last i) →
        allowed (fun i => if split i then last i else first i)) ∧
    ¬ (∀ word, allowed word ↔ ∀ t, (∑ i, labels t i (word i)) = targets t) := by sorry
