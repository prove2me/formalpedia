-- Prove2me | Theorems.hex_9e.hex_33.Thm_OrientedProductFreeDichotomy_cardFin_bijection
-- name    : OrientedProductFreeDichotomy.cardFin_bijection
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:40:33.96237+00:00
-- url     : https://prove2.me/theorems/9e33cbe9-7908-59c5-836d-50d44c0101a2
-- title:
--   Card Fin bijection: Theorem 10 (Universal Bijection Invariance of `cardFin`, `[propext]` only):
-- statement:
--   Theorem 10 (Universal Bijection Invariance of `cardFin`, `[propext]` only):
--       For any bijection `(f, g)` on `Fin n` and any predicate `P : Fin n → Bool`,
--       `cardFin (P ∘ f) = cardFin P`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.cardFin_bijection` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L784-L873

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_bijection :
    ∀ {n : Nat} (P : Fin n → Bool) (f g : Fin n → Fin n),
      (∀ x : Fin n, g (f x) = x) →
      (∀ y : Fin n, f (g y) = y) →
      cardFin (fun x => P (f x)) = cardFin P := by sorry
