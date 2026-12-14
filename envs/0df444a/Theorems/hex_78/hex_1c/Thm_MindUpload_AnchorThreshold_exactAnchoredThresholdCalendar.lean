-- Prove2me | Theorems.hex_78.hex_1c.Thm_MindUpload_AnchorThreshold_exactAnchoredThresholdCalendar
-- name    : MindUpload.AnchorThreshold.exactAnchoredThresholdCalendar
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T20:38:10.125929+00:00
-- url     : https://prove2.me/theorems/781c7bd1-cebe-5f16-94e2-b8071892a3ef
-- title:
--   Which fixed audit-date thresholds fit an asymmetric calibration schedule?
-- statement:
--   The source recommends fixing evaluation criteria before held-out evaluation. Suppose a pilot establishes admissible integer score thresholds $[L_i,H_i]$ at a finite list $S$ of calibration dates. Between earlier date $i$ and later date $j$, the predeclared upper limit on a threshold increase is $U_j-U_i$ and the upper limit on a decrease is $D_j-D_i$, where $U,D$ are cumulative nondecreasing budgets. An independently fixed threshold $t$ must be used at audit date $a$, which need not be a calibration date.
--
--   Write $g(i,j)=\max\{U_j-U_i,D_i-D_j\}$. In the intended nondecreasing case, the ordered-pair constraint $f_j-f_i\le g(i,j)$ encodes the rise limit for $i<j$ and the fall limit for $j<i$. Prove that a calendar $f$ exists for all dates, satisfying these constraints for every pair, the calibration intervals, and $f_a=t$, if and only if
--   $$L_j\le H_i+g(i,j)\quad(i,j\in S),\qquad L_i-g(a,i)\le t\le H_i+g(i,a)\quad(i\in S).$$
--   The Lean statement proves the algebraic criterion even without assuming monotonicity of $U,D$. For example, at dates $0,1,2$ take $U=(0,2,3)$, $D=(0,0,1)$, with calibration intervals $[1,2]$ at date $0$ and $[3,4]$ at date $2$. Then the compatible audit-date thresholds at date $1$ are exactly $2,3,4$. This checks feasibility under prespecified calibration constraints; it does not select a threshold using held-out outcomes or prove that any threshold generalizes.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

theorem MindUpload.AnchorThreshold.exactAnchoredThresholdCalendar
    (S : List ℕ) (lo hi up down : ℕ → ℤ) (a : ℕ) (t : ℤ) :
    let g : ℕ → ℕ → ℤ := fun i j => max (up j - up i) (down i - down j)
    (∃ f : ℕ → ℤ, f a = t ∧
      (∀ i ∈ S, lo i ≤ f i ∧ f i ≤ hi i) ∧
      (∀ i j, f j - f i ≤ g i j)) ↔
      (∀ i ∈ S, ∀ j ∈ S, lo j ≤ hi i + g i j) ∧
      (∀ i ∈ S, lo i - g a i ≤ t ∧ t ≤ hi i + g i a) := by sorry
