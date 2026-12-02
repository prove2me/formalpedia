-- Prove2me | Theorems.hex_b0.hex_3a.Thm_FixedMachinePrec_normalized_prefix_center
-- name    : FixedMachinePrec.normalized_prefix_center
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T13:47:55.719457+00:00
-- url     : https://prove2.me/theorems/b03ab83f-28a7-5cfb-8290-1aca446e5237
-- title:
--   Normalized center in the first proper prefix, in both frames
-- statement:
--   Remove the last slot $Z$ of a complete feasible schedule with at least three slots. On the remaining domain put the strict predecessors of $Z$ first, sorting each of the two priority blocks by the given topological rank. This is a priority order. There is a normalized full schedule of the prefix that can replace the original prefix while fixing $Z$, and an actual center which separates the predecessor block forward and its complement after reversal.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem normalized_prefix_center {N : ℕ} (m : ℕ) (hm : 3 ≤ m) (p : Fin N → Fin N → Prop) [DecidableRel p]
    (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank) (S : List (Finset (Fin N)))
    (hS : IsFullSchedule p m Finset.univ S) (many : 3 ≤ S.length) :
    let V := slotsBetween S 0 S.length
    let Z := S.getD (S.length-1) ∅
    let I := V ∩ predCone p Z
    ∃ (U : List (Finset (Fin N))) (A B : List (Fin N)) (c : ℕ),
      IsPriorityList p V (A++B) ∧ A.toFinset = I ∧ B.toFinset = V \ I ∧
      A.Pairwise (fun x y => rank x < rank y) ∧ B.Pairwise (fun x y => rank x < rank y) ∧
      IsNormalized p m V (A++B) U ∧ IsFullSchedule p m Finset.univ (U++[Z]) ∧
      Separates p U I c ∧ Separates (fun x y => p y x) U.reverse (V \ I) (U.length+1-c) := by sorry

end FixedMachinePrec
