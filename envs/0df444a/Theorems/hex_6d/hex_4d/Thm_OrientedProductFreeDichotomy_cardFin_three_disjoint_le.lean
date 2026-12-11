-- Prove2me | Theorems.hex_6d.hex_4d.Thm_OrientedProductFreeDichotomy_cardFin_three_disjoint_le
-- name    : OrientedProductFreeDichotomy.cardFin_three_disjoint_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:38.114077+00:00
-- url     : https://prove2.me/theorems/6d4d8cfb-5096-51f9-b859-5aff48d12dc0
-- title:
--   Card Fin three disjoint le: Theorem 12 (Three Pairwise-Disjoint Subsets Sum Bound, 0 axioms)
-- statement:
--   Theorem 12 (Three Pairwise-Disjoint Subsets Sum Bound, 0 axioms).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.cardFin_three_disjoint_le` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L898-L914

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_three_disjoint_le {n : Nat} (A B C : Fin n → Bool)
    (hAB : ∀ x : Fin n, A x = true → B x = false)
    (hAC : ∀ x : Fin n, A x = true → C x = false)
    (hBC : ∀ x : Fin n, B x = true → C x = false) :
    cardFin A + cardFin B + cardFin C ≤ n := by sorry
