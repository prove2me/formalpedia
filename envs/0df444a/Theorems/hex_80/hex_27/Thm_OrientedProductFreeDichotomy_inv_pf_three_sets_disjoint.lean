-- Prove2me | Theorems.hex_80.hex_27.Thm_OrientedProductFreeDichotomy_inv_pf_three_sets_disjoint
-- name    : OrientedProductFreeDichotomy.inv_pf_three_sets_disjoint
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:43:10.678481+00:00
-- url     : https://prove2.me/theorems/80273cbd-8b1a-5d92-9052-c10ed80f13d6
-- title:
--   Inv pf three sets disjoint: Theorem 3 (Universal Three-Set Pairwise Disjointness, Theorem 2.1(2)):
-- statement:
--   Theorem 3 (Universal Three-Set Pairwise Disjointness, Theorem 2.1(2)):
--       For ANY oriented product-free set S in ANY group G and ANY s in S, the three sets
--       S, S^{-1}, and s^{-1}S are pairwise disjoint (immediately forcing 3|S| <= |G|).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.inv_pf_three_sets_disjoint` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L170-L189

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.inv_pf_three_sets_disjoint {G : Type} (Gops : GroupOps G) (S : G → Prop)
    (hInvPF : IsInvPF Gops S) (s : G) (hs : S s) :
    (∀ g : G, S g → ¬ S (Gops.inv g)) ∧
    (∀ t u : G, S t → S u → t ≠ Gops.mul (Gops.inv s) u) ∧
    (∀ t u : G, S t → S u → Gops.inv t ≠ Gops.mul (Gops.inv s) u) := by sorry
