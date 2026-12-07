-- Prove2me | Theorems.hex_9e.hex_51.Thm_MindUpload_RoundedComposition_auditRoundedComposition
-- name    : MindUpload.RoundedComposition.auditRoundedComposition
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T06:37:54.626579+00:00
-- url     : https://prove2.me/theorems/9e51f927-a50b-5a95-b7e6-5c649fd368ed
-- title:
--   Exact joint audit of rounded category percentages with a known total count
-- statement:
--   OpenRI checks whether printed numerical reports can be explained by rounding at their printed precision. Extend this idea to a report of mutually exclusive and exhaustive categories, with known positive sample size $n$. For each printed proportion choose its corresponding half-open rounding bin $[a_i/d,b_i/d)$, where $d$ is a common positive integer denominator and the endpoints may extend outside $[0,1]$. A common denominator allows different printed precisions. For example, a whole percentage $r$ rounded half-up has $a_i=2r-1$, $b_i=2r+1$, $d=200$.
--
--   Set
--   $$
--    L_i=\max\left(0,\left\lfloor\frac{n a_i-1}{d}\right\rfloor+1\right),\qquad
--    U_i=\min\left(n,\left\lfloor\frac{n b_i-1}{d}\right\rfloor\right).
--   $$
--   Prove that there is one vector of integer category counts, summing to $n$, whose proportions reproduce every reported bin if and only if each $L_i\le U_i$ and $\sum_i L_i\le n\le\sum_i U_i$. Here the upper edge is strict before converting to integer bounds; the lower edge is inclusive.
--
--   This audits joint compatibility, not merely whether the displayed percentages add to 100. For example, at $n=69$, whole percentages 14, 14 and 72 sum to 100 and are individually possible, but they force counts 10, 10 and 50, which do not sum to 69. The result assumes one known denominator and a disjoint exhaustive partition; a reported inconsistency under these assumptions does not by itself establish a reporting error.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Forall2

namespace MindUpload.RoundedComposition

theorem auditRoundedComposition (n d : ℤ) (p : List (ℤ × ℤ))
    (_hp : 0 < n) (hd : 0 < d) :
    let lo := fun w : ℤ × ℤ => max 0 ((n*w.1-1)/d+1)
    let hi := fun w : ℤ × ℤ => min n ((n*w.2-1)/d)
    let valid := fun w : ℤ × ℤ => fun k : ℤ =>
      0 ≤ k ∧ k ≤ n ∧ n*w.1 ≤ k*d ∧ k*d < n*w.2
    (∃ v : List ℤ, List.Forall₂ valid p v ∧ v.sum = n) ↔
    (∀ w ∈ p, lo w ≤ hi w) ∧ (p.map lo).sum ≤ n ∧ n ≤ (p.map hi).sum := by sorry

end MindUpload.RoundedComposition
