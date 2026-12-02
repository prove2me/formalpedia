-- Prove2me | Theorems.hex_5e.hex_00.Thm_PairChargedExchange_nonseparable_shortest_basis_exchange
-- name    : PairChargedExchange.nonseparable_shortest_basis_exchange
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T15:13:10.139163+00:00
-- url     : https://prove2.me/theorems/5e00edd3-be7a-54c1-9b82-e18d8af2454c
-- title:
--   Pair-dependent prices of shortest rank-two basis exchanges need not separate
-- statement:
--   Represent six labelled elements by e1,e1,e2,e2,(1,1),(1,2) in the plane over F3. The last two form the starting basis; targets choose one of the first and one of the second parallel pair. Charge a shortest exchange by the incoming/outgoing label parity. Both orders for both matchings are feasible. The minima are 1 on the diagonal and 0 off it, not the sum of two integer functions of the selected indices. This is not an algorithm or a statement about element-additive weights.
-- source:
--   Explicit six-element vector configuration and enumerated two-exchange witness. Classical basis exchange background: R. A. Brualdi, Comments on bases in dependence structures (1969), doi:10.1017/S000497270004140X.

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

theorem PairChargedExchange.nonseparable_shortest_basis_exchange :
    let vec : Fin 6 → Fin 3 × Fin 3 := fun i => if i<2 then (1,0) else if i<4 then (0,1) else if i=4 then (1,1) else (1,2)
    let basis := fun i j : Fin 6 => (vec i).1 * (vec j).2 ≠ (vec j).1 * (vec i).2
    let charge := fun (incoming : Fin 6) (outgoing : Fin 6) => if incoming.val % 2 = outgoing.val % 2 then (0:ℕ) else 1
    let a := fun i : Fin 2 => (⟨i.val,by omega⟩ : Fin 6)
    let b := fun j : Fin 2 => (⟨2+j.val,by omega⟩ : Fin 6)
    let costs := fun i j : Fin 2 => {k : ℕ | ∃ u v : Fin 6, ({u,v} : Finset (Fin 6)) = {4,5} ∧
      basis u v ∧ (basis (a i) v ∨ basis u (b j)) ∧ basis (a i) (b j) ∧ k=charge (a i) u+charge (b j) v}
    (¬basis 0 1 ∧ ¬basis 2 3 ∧ basis 4 5) ∧
    (∀ i j : Fin 2, ∀ u v : Fin 6, ({u,v} : Finset (Fin 6))={4,5} → basis (a i) v ∧ basis u (b j) ∧ basis (a i) (b j)) ∧
    (∀ i j : Fin 2, IsLeast (costs i j) (if i=j then 1 else 0)) ∧
    ¬∃ f g : Fin 2 → ℤ, ∀ i j : Fin 2, f i+g j = (if i=j then 1 else 0) := by sorry
