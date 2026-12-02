-- Prove2me | Theorems.hex_68.hex_b3.Thm_FixedMachinePrec_reversed_ranked_suffix_schedule
-- name    : FixedMachinePrec.reversed_ranked_suffix_schedule
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T17:25:33.002243+00:00
-- url     : https://prove2.me/theorems/68b3cce4-073c-544c-bc8e-69fc2f7df8d6
-- title:
--   Normalize and mark a suffix in the reversed frame
-- statement:
--   Given a feasible full witness and an actual separator, reverse the suffix strictly after the separator. Normalize it for the priority order listing the local part of the complementary ideal first, with reversed global rank in each block. The rank walk produces common-cutoff marks and spare endpoint jobs there. Splicing the reverse of this local witness back into the input schedule preserves feasibility and the strict prefix before the original center.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem reversed_ranked_suffix_schedule {N : ℕ} (m : ℕ) (hm : 3 ≤ m) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (W I : Finset (Fin N)) (S : List (Finset (Fin N))) (hs : IsFullSchedule p m W S) (c : ℕ) (sep : Separates p S I c) :
    let rev := fun x y => p y x
    let rr := fun x => N+1-rank x
    let E := unionSlots (S.drop c)
    let K := E ∩ (W \ I)
    ∃ U marks last, (∃ A B, A.toFinset=K ∧ B.toFinset=E \ K ∧ A.Pairwise (fun x y => rr x < rr y) ∧ B.Pairwise (fun x y => rr x < rr y) ∧ IsPriorityList rev E (A++B) ∧ IsNormalized rev m E (A++B) U) ∧ IsFullSchedule rev m E U ∧ U.length = (S.drop c).length ∧
      IsFullSchedule p m W (S.take c ++ U.reverse) ∧
      slotsBetween (S.take c ++ U.reverse) 0 c = slotsBetween S 0 c ∧
      let sep' := fun L t => if t=0 then L=∅ else Separates rev U L t
      (0::marks).Pairwise (· < ·) ∧ (0::marks).getLast? = some last ∧ sep' K last ∧
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ U.length ∧ ∃ k ≤ N, Separates rev U (K.filter fun x => rr x ≤ k) t) ∧
      (0::marks).IsChain (fun a b => ∃ k ≤ N, let L := K.filter fun x => rr x ≤ k
        sep' L a ∧ sep' L b ∧ ∃ e ∈ U.getD (b-1) ∅, ∀ y ∈ E \ L, ¬rev y e) := by sorry

end FixedMachinePrec
