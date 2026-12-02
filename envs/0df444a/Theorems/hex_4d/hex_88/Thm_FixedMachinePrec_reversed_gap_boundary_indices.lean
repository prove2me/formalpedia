-- Prove2me | Theorems.hex_4d.hex_88.Thm_FixedMachinePrec_reversed_gap_boundary_indices
-- name    : FixedMachinePrec.reversed_gap_boundary_indices
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T17:37:09.031935+00:00
-- url     : https://prove2.me/theorems/4d882c71-58fe-5b85-863f-7ff1e2a75254
-- title:
--   Recover the working-frame endpoints of every opposite-side gap
-- statement:
--   Reflect a strictly increasing list of local marks back to input time, prepending the center and adjoining the two exterior boundaries. Every resulting gap other than the initial prefix corresponds to consecutive working-frame positions, including the final pair ending at the center. Any edge property of the original chain extended to the center holds for that pair.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem reversed_gap_boundary_indices {N : ℕ} (S : List (Finset (Fin N))) (center n v : ℕ) (hc : 1 ≤ center) (hv : center+v=n+1)
    (hs : S.length=n) (marks : List ℕ) (last : ℕ) (order : (0::marks).Pairwise (· < ·))
    (range : ∀ t ∈ marks, 0<t ∧ t<v) (ending : (0::marks).getLast? = some last)
    (R : ℕ → ℕ → Prop) (walk : (0::marks).IsChain R) (term : R last v) (vpos : 0<v) :
    let g := fun q : ℕ => n+1-q
    let actual := center :: marks.reverse.map g
    ∀ A ∈ gaps S actual, A ≠ slotsBetween S 0 center →
      ∃ p q, p<q ∧ q≤v ∧ R p q ∧ (p=0 ∨ p∈marks) ∧ (q=v ∨ q∈marks) ∧ A = slotsBetween S (g q) (g p) := by sorry

end FixedMachinePrec
