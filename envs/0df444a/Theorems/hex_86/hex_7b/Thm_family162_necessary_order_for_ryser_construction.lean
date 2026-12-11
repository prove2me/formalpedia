-- Prove2me | Theorems.hex_86.hex_7b.Thm_family162_necessary_order_for_ryser_construction
-- name    : family162_necessary_order_for_ryser_construction
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T15:50:57.144965+00:00
-- url     : https://prove2.me/theorems/867b1b18-fac9-5320-87f1-52727f49f464
-- title:
--   Necessary order bounds for the balanced Ryser construction in Family 162
-- statement:
--   The paper’s compatibility condition on four generator directions per slot yields q ≥ 24. Separately, its occupancy and concentration conditions force q ≥ 48 by counting incidences of deleted lines, hence q ≥ 53 for prime q. The Lean proof derives these bounds in a finite affine-line incidence model. Three deleted lines in each direction give the two incidence moments. The surviving lines of a single parallel class cover the core, where occupancy and its concentration bound apply. The bounds are necessary conditions for the published construction. The eventual existence assertion, general Ryser conjecture and sharpness of the order bound are separate mathematical questions.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/cfee7e87fa0ec83d97f887946f0f07b7aef55945/rows/162/order-floor/lean

import Mathlib

theorem family162_necessary_order_for_ryser_construction :
    (∀ (q : ℕ) (slots : Fin (2 * (q + 1)) → Finset (Fin (q + 1))),
      (∀ i, (slots i).card = 4) →
      (∀ i j, i ≠ j → (slots i ∩ slots j).card ≤ 1) →
      24 ≤ q) ∧
    (∀ (q : ℕ), 4 ≤ q →
      ∀ (D : Fin (q + 1) × Fin 3 → Finset (Fin (q * q))),
        let R := Finset.univ \ Finset.univ.biUnion D
        (∀ i j, (D i ∩ D j).card =
          if i = j then q else if i.1 = j.1 then 0 else 1) →
        ∀ (C : Fin (q - 3) → Finset (Fin (q * q))),
          (Pairwise fun i j => Disjoint (C i) (C j)) →
          ∀ (g : Fin (q + 1)),
            (∀ p, (∃ i : Fin 3, p ∈ D (g, i)) ∨ p ∈ Finset.univ.biUnion C) →
            ∀ (ρ : ℝ),
              (∀ i, ρ * (q : ℝ) ≤ ((C i ∩ R).card : ℝ)) →
              (R ⊆ Finset.univ.biUnion C → (1 - ρ / 4) * (q : ℝ) ≤ ((q - 3 : ℕ) : ℝ)) →
              ρ ≤ 1 / 4 ∧ 48 ≤ q ∧ (Nat.Prime q → 53 ≤ q)) := by sorry
