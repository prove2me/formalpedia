-- Prove2me | Theorems.hex_4a.hex_80.Thm_OrientedProductFreeDichotomy_cardFinAux_zero_of_false
-- name    : OrientedProductFreeDichotomy.cardFinAux_zero_of_false
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:44:05.458252+00:00
-- url     : https://prove2.me/theorems/4a80a895-5011-5646-bbac-047b1bd138ef
-- title:
--   Card Fin Aux zero of false (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.cardFinAux_zero_of_false` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L620-L627

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.cardFinAux_zero_of_false {n : Nat} (P : Fin n → Bool)
    (h : ∀ x : Fin n, P x = false) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk = 0 := by sorry
