-- Prove2me | Theorems.hex_61.hex_00.Thm_FixedMachinePrec_left_sentinel_prefix_step
-- name    : FixedMachinePrec.left_sentinel_prefix_step
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T17:55:13.765256+00:00
-- url     : https://prove2.me/theorems/61003bf7-18f8-53b0-bc92-8b6581eb61fe
-- title:
--   One same-direction prefix step with arbitrary exterior slots
-- statement:
--   For a large prefix of a complete feasible schedule followed by its boundary and any exterior suffix, choose a replacement prefix and center separating the boundary-predecessor ideal. The unchanged exterior remains feasible. The strict center prefix is globally the center predecessor cone union the old boundary predecessor cone minus the weak center successor cone. Its full slice has fewer jobs; if nonempty with at most one slot of jobs it is a full antichain. This holds regardless of how many ancestor slots have accumulated after the boundary.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem left_sentinel_prefix_step {N m : ℕ} (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (P : List (Finset (Fin N))) (B : Finset (Fin N)) (R : List (Finset (Fin N)))
    (whole : IsFullSchedule prec m Finset.univ (P ++ B :: R)) (W : Finset (Fin N)) (localP : IsFullSchedule prec m W P) (big : m<W.card) :
    ∃ S c, IsFullSchedule prec m W S ∧ IsFullSchedule prec m Finset.univ (S ++ B :: R) ∧
      Separates prec S (W ∩ predCone prec B) c ∧ Separates (fun x y => prec y x) S.reverse (W \ (W ∩ predCone prec B)) (S.length+1-c) ∧
      let C := S.getD (c-1) ∅
      let V := slotsBetween S 0 c
      predCone prec B ⊆ W ∧ V = predCone prec C ∪ (predCone prec B \ weakSuccCone prec C) ∧
      S.take (c-1) ++ C :: S.drop c = S ∧ IsFullSchedule prec m V (S.take (c-1)) ∧ V.card < W.card ∧
      (V.Nonempty → V.card ≤ m → V.card=m ∧ IsAntichainSet prec V) := by sorry

end FixedMachinePrec
