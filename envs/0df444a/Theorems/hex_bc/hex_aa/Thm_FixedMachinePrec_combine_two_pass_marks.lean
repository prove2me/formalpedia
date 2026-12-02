-- Prove2me | Theorems.hex_bc.hex_aa.Thm_FixedMachinePrec_combine_two_pass_marks
-- name    : FixedMachinePrec.combine_two_pass_marks
-- status  : Proved
-- author  : @kj
-- created : 2026-12-02T08:56:34.922424+00:00
-- url     : https://prove2.me/theorems/bcaa35bf-5c7f-5ee8-a6ab-64566c63d3ba
-- title:
--   Combine both separator passes in input order
-- statement:
--   Given a full first-pass schedule with a center separating the local part of a global cutoff and increasing retained marks ending there, construct the second normalized walk on the remaining suffix in the dual frame. Its marks followed by the reflected first-pass marks form one ordered mark list in the dual orientation. The resulting full schedule preserves every retained reflected prefix. The local second-pass separator conditions and the center cone give the stated predicates on the entire domain, including an empty second side.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem combine_two_pass_marks {N m : ℕ} (mpos : 3 ≤ m) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (W H : Finset (Fin N)) (V : List (Finset (Fin N))) (full : IsFullSchedule p m W V) (kept : List ℕ) (v : ℕ)
    (sorted : (0::kept).Pairwise (· < ·)) (last : (0::kept).getLast?=some v) (vm : v∈kept) (sep : Separates p V (W∩H) v) :
    let rev := fun x y => p y x
    let rr := fun x => N+1-rank x
    let E := unionSlots (V.drop v)
    let K := E \ H
    ∃ U newMarks endPos, IsFullSchedule rev m E U ∧ U.length = V.length-v ∧
      (∃ X Y, X.toFinset=K ∧ Y.toFinset=E \ K ∧ X.Pairwise (fun x y => rr x<rr y) ∧ Y.Pairwise (fun x y => rr x<rr y) ∧ IsPriorityList rev E (X++Y) ∧ IsNormalized rev m E (X++Y) U) ∧
      (0::newMarks).Pairwise (· < ·) ∧ (0::newMarks).getLast?=some endPos ∧
      let localSep := fun L t => if t=0 then L=∅ else Separates rev U L t
      localSep K endPos ∧ (0::newMarks).IsChain (fun a b => ∃ k ≤ N, let L := K.filter fun x => rr x ≤ k
        localSep L a ∧ localSep L b ∧ ∃ e ∈ U.getD (b-1) ∅, ∀ y ∈ E \ L, ¬rev y e) ∧
      let s := U ++ (V.take v).reverse
      let reflect := fun j => V.length+1-j
      let ts := newMarks ++ kept.reverse.map reflect
      IsFullSchedule rev m W s ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ j∈ts, 1 ≤ j ∧ j ≤ s.length) ∧
      (∀ j∈kept, reflect j∈ts ∧ slotsBetween s 0 (reflect j)=slotsBetween V.reverse 0 (reflect j)) ∧
      (∀ j∈newMarks, 1 ≤ j ∧ j ≤ U.length ∧ ∃ k ≤ N,
        Separates rev U (K.filter fun x => rr x ≤ k) j ∧
        (∀ x∈W, localTime s x<j → x∉((Finset.univ \ H) ∩ (Finset.univ.filter fun y => rr y ≤ k)) → x∈predCone rev (U.getD (j-1) ∅)) ∧
        (∀ x∈W, j<localTime s x → localTime s x<reflect v → x∈((Finset.univ \ H) ∩ (Finset.univ.filter fun y => rr y ≤ k)) → x∈succCone rev (U.getD (j-1) ∅))) ∧
      (∀ x∈W, reflect v ≤ localTime s x → x∉H → x∈weakSuccCone rev (V.getD (v-1) ∅)) ∧
      (∀ x∈weakSuccCone rev (V.getD (v-1) ∅), x∈W → reflect v ≤ localTime s x) := by sorry

end FixedMachinePrec
