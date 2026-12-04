-- Prove2me | Theorems.hex_c9.hex_4b.Thm_MindUploadPreservation_pooled_outcome_sharp_gap
-- name    : MindUploadPreservation.pooled_outcome_sharp_gap
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T14:32:26.862019+00:00
-- url     : https://prove2.me/theorems/c94b9ee2-d3c9-5b54-b570-57482beb1adb
-- title:
--   Sharp functional pass-rate gap with missing group outcomes and a pooled pass total
-- statement:
--   Two prespecified synthetic cohorts A and B have fixed denominators $n_A,n_B>0$, observed functional passes $a,b$, and unavailable binary readouts on $u,v$ units respectively. Cases with unavailable outcomes stay in the denominators. For a sensitivity scenario, suppose exactly $t$ of the $u+v$ unavailable results are passes overall, without group attribution, where $0\le t\le u+v$. No random missingness assumption is made.
--
--   For integers $x,y$ allocating these passes subject to $0\le x\le u$, $0\le y\le v$, and $x+y=t$, let $G(x,y)=n_B(a+x)-n_A(b+y)$, the full-cohort pass-rate difference scaled by $n_A n_B$. Prove that the exact minimum and maximum over all allocations are $G(L,t-L)$ and $G(U,t-U)$, where $L=\max(0,t-v)$ and $U=\min(u,t)$, and show both are attained. Thus a strictly positive lower endpoint certifies A's higher pass rate for that scenario; a nonpositive lower endpoint rules out that robust claim. This is a finite sensitivity certificate for independently measured binary function, not a confidence interval, a causal effect, or an assertion that structural preservation predicts function.
-- source:
--   mind-upload.com, Research guide, Six experiments built from the literature, item 4 (R07–R08), which calls for keeping failures in denominators and separately evaluating an independent retained-memory task: https://mind-upload.com/action.html . The binary endpoint, arbitrary missingness and pooled total are explicit assumptions of this synthetic sensitivity problem, not biological evidence or a protocol.

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace MindUploadPreservation

theorem pooled_outcome_sharp_gap
    (nA nB a b u v t : ℤ)
    (hnA : 0 < nA) (hnB : 0 < nB)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcA : a + u ≤ nA) (hcB : b + v ≤ nB)
    (ht : 0 ≤ t) (ht' : t ≤ u + v) :
    let lo := max 0 (t - v)
    let hi := min u t
    let gap := fun x y : ℤ => nB * (a + x) - nA * (b + y)
    (∀ x y : ℤ, 0 ≤ x → x ≤ u → 0 ≤ y → y ≤ v → x + y = t →
      gap lo (t - lo) ≤ gap x y ∧ gap x y ≤ gap hi (t - hi)) ∧
    (∃ x y : ℤ, 0 ≤ x ∧ x ≤ u ∧ 0 ≤ y ∧ y ≤ v ∧ x + y = t ∧
      gap x y = gap lo (t - lo)) ∧
    (∃ x y : ℤ, 0 ≤ x ∧ x ≤ u ∧ 0 ≤ y ∧ y ≤ v ∧ x + y = t ∧
      gap x y = gap hi (t - hi)) := by sorry
end MindUploadPreservation
