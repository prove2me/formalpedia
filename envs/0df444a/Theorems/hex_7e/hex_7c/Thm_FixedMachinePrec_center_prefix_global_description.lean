-- Prove2me | Theorems.hex_7e.hex_7c.Thm_FixedMachinePrec_center_prefix_global_description
-- name    : FixedMachinePrec.center_prefix_global_description
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T15:22:41.584431+00:00
-- url     : https://prove2.me/theorems/7e7cf15b-3a8a-50da-8b8f-050a378b87a1
-- title:
--   Exact global description of the first center prefix
-- statement:
--   Suppose a full schedule of W followed by one final slot Z covers the whole ground set, and a center separates the strict predecessors of Z on W. The open prefix before the center is globally the predecessor cone of its slot union the predecessor cone of Z minus the weak successor cone of the center slot. The restricted prefix schedule is full and every high prefix job precedes the center slot.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem center_prefix_global_description {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hm : 3 ≤ m) (hp : IsStrictOrder' p)
    (S : List (Finset (Fin N))) (Z : Finset (Fin N)) (W : Finset (Fin N)) (c : ℕ)
    (hs : IsFullSchedule p m W S) (whole : IsFullSchedule p m Finset.univ (S++[Z])) (cover : W=Finset.univ \ Z)
    (sep : Separates p S (W ∩ predCone p Z) c) :
    let C := S.getD (c-1) ∅
    let A := slotsBetween S 0 c
    A = predCone p C ∪ (predCone p Z \ weakSuccCone p C) ∧ IsFullSchedule p m A (S.take (c-1)) ∧
    (∀ x ∈ A, x ∉ W ∩ predCone p Z → x ∈ predCone p C) := by sorry

end FixedMachinePrec
