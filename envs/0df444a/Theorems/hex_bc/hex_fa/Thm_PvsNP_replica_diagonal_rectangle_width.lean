-- Prove2me | Theorems.hex_bc.hex_fa.Thm_PvsNP_replica_diagonal_rectangle_width
-- name    : PvsNP.replica_diagonal_rectangle_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:32:37.477327+00:00
-- url     : https://prove2.me/theorems/bcfa7f5b-2867-5087-99c0-f86a67ad285e
-- title:
--   Exact rectangles covering equality of XOR replica tapes
-- statement:
--   A replica of a Boolean seed lists the seed mixed by XOR with every same-width Boolean mask. Any cover that detects equality of these replicas with pairs of independent view predicates needs at least two to the seed width alternatives.
-- source:
--   Diagonal rectangle counting and explicit XOR replica views.

import Mathlib

theorem PvsNP.replica_diagonal_rectangle_width {width : ℕ} {Part : Type} [Fintype Part]
    (leftGuard rightGuard : Part → (((Fin width → Bool) × Fin width) → Bool) → Prop)
    (cover : ∀ x y : Fin width → Bool,
      let replica := fun (s : Fin width → Bool) (p : (Fin width → Bool) × Fin width) =>
        xor (s p.2) (p.1 p.2)
      (∃ p, leftGuard p (replica x) ∧ rightGuard p (replica y)) ↔ replica x = replica y) :
    2 ^ width ≤ Fintype.card Part := by sorry
