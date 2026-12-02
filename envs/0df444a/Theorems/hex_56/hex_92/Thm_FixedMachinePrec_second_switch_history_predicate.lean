-- Prove2me | Theorems.hex_56.hex_92.Thm_FixedMachinePrec_second_switch_history_predicate
-- name    : FixedMachinePrec.second_switch_history_predicate
-- status  : Proved
-- author  : @kj
-- created : 2026-12-02T09:22:11.448868+00:00
-- url     : https://prove2.me/theorems/5692242c-b290-505b-9402-352468884ee7
-- title:
--   The historical switch predicate at the second frame reversal
-- statement:
--   In the switched rank-gap construction let C be the right endpoint, B the old center, and Z the old final slot. In the input frame remove the weak predecessor cones of C and B and the strict predecessor cone of Z, then impose the rank suffix corresponding to the historical cutoff. This global upset covers every gap job outside the successor cone of C and has no job at or before C in the complete witness. Any further rank-suffix restriction has a four-leaf input-frame description. The terminal case C=B is included.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem second_switch_history_predicate {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (seed : Finset (Fin N)) (Z : Finset (Fin N)) (outside norm : List (Finset (Fin N)))
    (full : IsFullSchedule p m Finset.univ (norm++Z::outside)) (localS : IsFullSchedule p m seed norm)
    (v : ℕ) (centerSep : Separates p norm (seed∩predCone p Z) v) :
    let B := norm.getD (v-1) ∅
    let E := unionSlots (norm.drop v)
    let K := E \ predCone p Z
    let rev := fun x y => p y x
    let rr := fun x => N+1-rank x
    ∀ (U : List (Finset (Fin N))), IsFullSchedule rev m E U → U.length=norm.length-v →
    let s := norm.take v ++ U.reverse
    IsFullSchedule p m seed s →
    ∀ a b k, a<b → b≤U.length+1 → k≤N → (b=U.length+1 → k=N) →
    let low := K.filter fun x => rr x≤k
    (b<U.length+1 → Separates rev U low b) →
    let X := slotsBetween U a b
    let C := if b=U.length+1 then B else U.getD (b-1) ∅
    let G := (((Finset.univ \ weakPredCone p C) \ weakPredCone p B) \ predCone p Z) ∩ Atom.rankSuffixSet rank (N+1-k)
    (X \ succCone p C ⊆ G) ∧
    (∀ x∈G, norm.length+1-b < localTime (s++Z::outside) x) ∧
    (∀ x∈G, ∀ y, p x y → y∈G) ∧
    (∀ j, 1 ≤ j → j ≤ N+1 → G ∩ Atom.rankSuffixSet rank j ∈ family p rank m 4) := by sorry

end FixedMachinePrec
