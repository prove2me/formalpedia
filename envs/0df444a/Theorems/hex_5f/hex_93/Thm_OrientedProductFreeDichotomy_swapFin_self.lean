-- Prove2me | Theorems.hex_5f.hex_93.Thm_OrientedProductFreeDichotomy_swapFin_self
-- name    : OrientedProductFreeDichotomy.swapFin_self
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:45:15.00427+00:00
-- url     : https://prove2.me/theorems/5f93c6e6-5abf-5b76-a794-28bbb57e3da5
-- title:
--   Swap Fin self (ARR-2026-107NRVNAE89SD8PE)
-- statement:
--   Formalized theorem `OrientedProductFreeDichotomy.swapFin_self` from **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L723-L735

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.swapFin_self {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by sorry
