-- Prove2me | Theorems.hex_c7.hex_0b.Thm_OrientedProductFreeDichotomy_cardFinAux_disjoint_add
-- name    : OrientedProductFreeDichotomy.cardFinAux_disjoint_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:44:39.587087+00:00
-- url     : https://prove2.me/theorems/c70b64dd-3ce7-52da-bc02-982982787f92
-- title:
--   Card Fin Aux disjoint add (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFinAux_disjoint_add` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L875-L890

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFinAux_disjoint_add {n : Nat} (P Q : Fin n → Bool)
    (hDisj : ∀ x : Fin n, P x = true → Q x = false) :
    ∀ (k : Nat) (hk : k ≤ n),
      cardFinAux (fun x => P x || Q x) k hk = cardFinAux P k hk + cardFinAux Q k hk := by sorry
