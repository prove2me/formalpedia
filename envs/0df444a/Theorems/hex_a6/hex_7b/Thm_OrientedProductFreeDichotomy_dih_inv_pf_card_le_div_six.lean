-- Prove2me | Theorems.hex_a6.hex_7b.Thm_OrientedProductFreeDichotomy_dih_inv_pf_card_le_div_six
-- name    : OrientedProductFreeDichotomy.dih_inv_pf_card_le_div_six
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:42:41.499576+00:00
-- url     : https://prove2.me/theorems/a67b9a83-9dfa-5f85-8dcb-3125f4c6a066
-- title:
--   Dih inv pf card le div six: Theorem 21 (End-to-End Generalized Dihedral 1/6-Density Barrier, Theorem 4.1(1)):
-- statement:
--   Theorem 21 (End-to-End Generalized Dihedral 1/6-Density Barrier, Theorem 4.1(1)):
--       For any finite abelian group on `Fin n` and any oriented product-free
--       `S : Fin n × Bool → Bool` in `Dih(H)`, the reflection slice is empty (`cardFin V = 0`)
--       and `3 * (cardFin U + cardFin V) ≤ n` (i.e., `6 * |S| ≤ 2n = |Dih(H)|`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.dih_inv_pf_card_le_div_six` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L1421-L1446

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.dih_inv_pf_card_le_div_six {n : Nat} (Hops : AbGroupOps (Fin n))
    (S : Fin n × Bool → Bool)
    (hInvPF : IsInvPF (dihOps Hops) (fun x => S x = true)) :
    let U : Fin n → Bool := fun a => S (a, false)
    let V : Fin n → Bool := fun a => S (a, true)
    cardFin V = 0 ∧ 3 * (cardFin U + cardFin V) ≤ n := by sorry
