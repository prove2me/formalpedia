-- Prove2me | Theorems.hex_97.hex_b3.Thm_OrientedProductFreeDichotomy_cardFinAux_update_ge
-- name    : OrientedProductFreeDichotomy.cardFinAux_update_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:08.418102+00:00
-- url     : https://prove2.me/theorems/97b3031d-a747-5322-a7d3-c2efbbeaa301
-- title:
--   Card Fin Aux update ge (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFinAux_update_ge` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L676-L688

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFinAux_update_ge {n : Nat} (P : Fin n → Bool) (i : Fin n) (v : Bool) :
    ∀ (k : Nat) (hk : k ≤ n), k ≤ i.val →
      cardFinAux (updateFin P i v) k hk = cardFinAux P k hk := by sorry
