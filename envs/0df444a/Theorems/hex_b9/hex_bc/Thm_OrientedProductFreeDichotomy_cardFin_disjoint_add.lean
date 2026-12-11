-- Prove2me | Theorems.hex_b9.hex_bc.Thm_OrientedProductFreeDichotomy_cardFin_disjoint_add
-- name    : OrientedProductFreeDichotomy.cardFin_disjoint_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:26.056989+00:00
-- url     : https://prove2.me/theorems/b9bce382-76bc-5603-8655-bd117f242a6a
-- title:
--   Card Fin disjoint add: Theorem 11 (Disjoint-Union Additivity of `cardFin`, 0 axioms)
-- statement:
--   Theorem 11 (Disjoint-Union Additivity of `cardFin`, 0 axioms).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.cardFin_disjoint_add` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L892-L896

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_disjoint_add {n : Nat} (P Q : Fin n → Bool)
    (hDisj : ∀ x : Fin n, P x = true → Q x = false) :
    cardFin (fun x => P x || Q x) = cardFin P + cardFin Q := by sorry
