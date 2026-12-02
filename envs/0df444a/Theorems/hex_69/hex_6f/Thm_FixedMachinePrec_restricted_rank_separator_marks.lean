-- Prove2me | Theorems.hex_69.hex_6f.Thm_FixedMachinePrec_restricted_rank_separator_marks
-- name    : FixedMachinePrec.restricted_rank_separator_marks
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T17:25:32.214866+00:00
-- url     : https://prove2.me/theorems/696ffe47-b3d1-5963-9469-3e15e2e206dd
-- title:
--   Rank-cutoff promotion on a restricted ideal
-- statement:
--   Given a feasible full domain and a local ideal, list the ideal first, then its complement, in increasing global rank in each block. There is a normalized schedule and an increasing sequence of retained separator positions starting at the exterior zero. Consecutive positions separate a common global rank cutoff restricted to the ideal, and the destination has an unchargeable endpoint job. The last position separates the entire ideal. This includes an empty processed ideal or domain.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem restricted_rank_separator_marks {N : ℕ} (m : ℕ) (hm : 3 ≤ m) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p)
    (rank : Fin N → ℕ) (hr : IsTopoRank p rank) (E I : Finset (Fin N)) (ideal : IsIdealIn p E I)
    (hf : ∃ S, IsFullSchedule p m E S) :
    ∃ (pri : List (Fin N)) (S : List (Finset (Fin N))) (marks : List ℕ) (last : ℕ),
      (∃ A B, pri=A++B ∧ A.toFinset=I ∧ B.toFinset=E \ I ∧ A.Pairwise (fun x y => rank x < rank y) ∧ B.Pairwise (fun x y => rank x < rank y)) ∧
      IsPriorityList p E pri ∧ IsNormalized p m E pri S ∧
      let sep := fun L r => if r=0 then L = ∅ else Separates p S L r
      (0::marks).Pairwise (· < ·) ∧ (0::marks).getLast? = some last ∧ sep I last ∧
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length ∧ ∃ k ≤ N, Separates p S (I.filter fun x => rank x ≤ k) t) ∧
      (0::marks).IsChain (fun r t => ∃ k ≤ N, let L := I.filter fun x => rank x ≤ k
        sep L r ∧ sep L t ∧ ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ E \ L, ¬p y e) := by sorry

end FixedMachinePrec
