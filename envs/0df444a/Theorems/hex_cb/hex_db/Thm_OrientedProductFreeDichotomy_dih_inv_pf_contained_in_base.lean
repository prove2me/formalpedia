-- Prove2me | Theorems.hex_cb.hex_db.Thm_OrientedProductFreeDichotomy_dih_inv_pf_contained_in_base
-- name    : OrientedProductFreeDichotomy.dih_inv_pf_contained_in_base
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:43:22.961774+00:00
-- url     : https://prove2.me/theorems/cbdb1879-fd6f-59ba-a5e9-ebc69d29a74c
-- title:
--   Dih inv pf contained in base: Theorem 8 (Generalized Dihedral Oriented Collapse, Theorem 4.1(1)):
-- statement:
--   Theorem 8 (Generalized Dihedral Oriented Collapse, Theorem 4.1(1)):
--       For ANY abstract abelian group H, no oriented product-free subset S of Dih(H)
--       can contain any reflection (h, true) in sH! Hence S is contained in H.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.dih_inv_pf_contained_in_base` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L422-L429

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.dih_inv_pf_contained_in_base {H : Type} (Hops : AbGroupOps H) (S : H × Bool → Prop)
    (hInvPF : IsInvPF (dihOps Hops) S) (h : H) : ¬ S (h, true) := by sorry
