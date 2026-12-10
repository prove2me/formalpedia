-- Prove2me | Theorems.hex_99.hex_d1.Thm_OrientedProductFreeDichotomy_cardFin_update
-- name    : OrientedProductFreeDichotomy.cardFin_update
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:55.708772+00:00
-- url     : https://prove2.me/theorems/99d1e1dd-a17b-521b-928e-19092ba83773
-- title:
--   Card Fin update (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFin_update` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L714-L717

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFin_update {n : Nat} (P : Fin n → Bool) (i : Fin n) (v : Bool) :
    cardFin (updateFin P i v) + boolToNat (P i) =
      cardFin P + boolToNat v := by sorry
