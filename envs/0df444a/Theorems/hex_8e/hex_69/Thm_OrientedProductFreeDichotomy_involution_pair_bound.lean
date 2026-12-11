-- Prove2me | Theorems.hex_8e.hex_69.Thm_OrientedProductFreeDichotomy_involution_pair_bound
-- name    : OrientedProductFreeDichotomy.involution_pair_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:42:21.2191+00:00
-- url     : https://prove2.me/theorems/8e6943d1-0ed1-5076-b934-dd4b2d8eb0f5
-- title:
--   Involution pair bound: Theorem 20 (Universal Involution-Pair Obstruction on Any Finite Group, Theorem 2.1(3)):
-- statement:
--   Theorem 20 (Universal Involution-Pair Obstruction on Any Finite Group, Theorem 2.1(3)):
--       For any finite group on `Fin n` and any oriented product-free `S : Fin n → Bool`,
--       letting `I2(x) := (x ≠ 1 ∧ x^2 = 1)`, we have `2 * cardFin S + 1 + cardFin I2 ≤ n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OrientedProductFreeDichotomy.involution_pair_bound` from `lean/OrientedProductFreeDichotomy.lean` (`ARR-2026-107NRVNAE89SD8PE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean#L1355-L1419

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem OrientedProductFreeDichotomy.involution_pair_bound {n : Nat} (Gops : GroupOps (Fin n)) (S : Fin n → Bool)
    (hInvPF : IsInvPF Gops (fun x => S x = true)) :
    let I2 : Fin n → Bool := fun x => decide (x ≠ Gops.one) && decide (Gops.mul x x = Gops.one)
    2 * cardFin S + 1 + cardFin I2 ≤ n := by sorry
