-- Prove2me | Theorems.hex_66.hex_bf.Thm_MindUpload_SevereAgreement_exactSevereDisagreement
-- name    : MindUpload.SevereAgreement.exactSevereDisagreement
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T22:38:38.275775+00:00
-- url     : https://prove2.me/theorems/66bf8dbb-31bb-53bc-9b51-01dad092fdd4
-- title:
--   Exact severe disagreement counts from paired ordinal margins and total agreement
-- statement:
--   The validation guide motivates comparing models on matched conditions. Two scorers each assign a grade in $\{0,1,2\}$ to the same $n$ conditions. Row counts $r_i$ and column counts $c_i$ record the two grade histograms, each summing to $n$, but the pairing was lost. The archive also gives the exact number $T$ of identical grades. Call a disagreement severe if one scorer assigns 0 and the other assigns 2, in either order. Let $L$ be a proposed count of such disagreements.
--
--   Put $M=n-T$, $l_i=\max(0,\lceil(r_i+c_i-M)/2\rceil)$ and $u_i=\min(r_i,c_i)$. Prove that an integer contingency table with the specified margins, agreement count, and severe disagreement count exists if and only if there is an integer $d$ such that
--   $$
--   L=M-r_1-c_1+2d,\qquad l_1\le d\le u_1,\qquad l_0\le u_0,\quad l_2\le u_2,\qquad l_0+l_2\le T-d\le u_0+u_2.
--   $$
--   Here $d$ represents the number of pairs both graded 1. For example if both histograms are $(2,2,2)$ and $T=2$, the possible severe counts are $0,2,4$, not every integer between the extremes. This is a check of exact reported counts, not a claim about either scorer's accuracy or an assumption that the grades are equally spaced.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Tactic.Ring

namespace MindUpload.SevereAgreement

theorem exactSevereDisagreement
    (n r0 r1 r2 c0 c1 c2 T L : ℤ)
    (hr : r0+r1+r2=n) (hc : c0+c1+c2=n) :
    let M := n-T
    let lo (r c : ℤ) := max 0 ((r+c-M+1)/2)
    (∃ d0 d1 d2 x01 x02 x10 x12 x20 x21 : ℤ,
      0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧
      0 ≤ x01 ∧ 0 ≤ x02 ∧ 0 ≤ x10 ∧ 0 ≤ x12 ∧ 0 ≤ x20 ∧ 0 ≤ x21 ∧
      d0+x01+x02=r0 ∧ d1+x10+x12=r1 ∧ d2+x20+x21=r2 ∧
      d0+x10+x20=c0 ∧ d1+x01+x21=c1 ∧ d2+x02+x12=c2 ∧
      d0+d1+d2=T ∧ x02+x20=L) ↔
    (∃ d : ℤ, L=M-r1-c1+2*d ∧ lo r1 c1 ≤ d ∧ d ≤ min r1 c1 ∧
      lo r0 c0 ≤ min r0 c0 ∧ lo r2 c2 ≤ min r2 c2 ∧
      lo r0 c0+lo r2 c2 ≤ T-d ∧ T-d ≤ min r0 c0+min r2 c2) := by sorry

end MindUpload.SevereAgreement
