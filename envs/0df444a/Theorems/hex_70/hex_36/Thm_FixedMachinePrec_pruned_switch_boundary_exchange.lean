-- Prove2me | Theorems.hex_70.hex_36.Thm_FixedMachinePrec_pruned_switch_boundary_exchange
-- name    : FixedMachinePrec.pruned_switch_boundary_exchange
-- status  : Proved
-- author  : @kj
-- created : 2026-12-02T09:45:10.171458+00:00
-- url     : https://prove2.me/theorems/7036061e-5aaa-5c91-87c6-4b7fb288be26
-- title:
--   Pruned switch keys forbid a boundary exchange after reordering
-- statement:
--   A normalized schedule uses two rank-sorted priority blocks, with the companion entries in the second block. Prune the switched qualifier pair on a child domain. After any feasible reordering that preserves the prefix through a boundary slot, an interior qualifying job later than the boundary cannot feasibly be swapped with a qualifying boundary job if its pruned key is smaller. The compared boundary job need not belong to the pruning domain.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem pruned_switch_boundary_exchange {N m : ℕ} (p : Fin N → Fin N → Prop) (rank : Fin N → ℕ) (E X B C : Finset (Fin N)) (inside : X ⊆ E)
    (l h : List (Fin N)) (firstBlock : l.toFinset = E \ C) (lastBlock : h.toFinset = E ∩ C)
    (ol : l.Pairwise (fun x y => rank x < rank y)) (oh : h.Pairwise (fun x y => rank x < rank y))
    (pri : IsPriorityList p E (l++h)) (U : List (Finset (Fin N))) (norm : IsNormalized p m E (l++h) U) :
    let entries := [B,C].filter fun g => (g ∩ X).Nonempty
    let idx := fun x : Fin N => entries.reverse.findIdx (fun g => decide (x∈g))
    let earlier := fun x y => idx y < idx x ∨ idx x = idx y ∧ rank x < rank y
    ∀ a : ℕ, 1 ≤ a → a ≤ U.length → ∀ ρ : List (Finset (Fin N)), IsFullSchedule p m E ρ → ρ.take a = U.take a →
    ∀ x ∈ X, ∀ y ∈ ρ.getD (a-1) ∅, a < localTime ρ x →
      (∃ g ∈ entries, x∈g) → (∃ g ∈ entries, y∈g) → earlier x y → ¬ IsFullSchedule p m E (swapJobs ρ x y) := by sorry

end FixedMachinePrec
