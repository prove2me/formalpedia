-- Prove2me | Theorems.hex_80.hex_9b.Thm_OrientedProductFreeDichotomy_pf_disjoint_translate
-- name    : OrientedProductFreeDichotomy.pf_disjoint_translate
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:42:59.830652+00:00
-- url     : https://prove2.me/theorems/809bc5b1-a419-52f8-9280-0b0e528eefee
-- title:
--   Pf disjoint translate: Theorem 1: For any product-free set S and any s in S, 1 is not in S
-- statement:
--   Theorem 1: For any product-free set S and any s in S, 1 is not in S
--       and S is disjoint from sS.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.pf_disjoint_translate` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L116-L125

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.pf_disjoint_translate {G : Type} (Gops : GroupOps G) (S : G → Prop)
    (hPF : IsProductFree Gops S) :
    (¬ S Gops.one) ∧ (∀ s t : G, S s → S t → ¬ S (Gops.mul s t)) := by sorry
