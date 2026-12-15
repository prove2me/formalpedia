-- Prove2me | Theorems.hex_4a.hex_fc.Thm_P06C11Theorem
-- name    : P06C11Theorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:05:25.321315+00:00
-- url     : https://prove2.me/theorems/4afc67a9-c476-58b6-86ac-99b9fa891f3a
-- title:
--   Exact Boolean lift degrees for $p^2+p$: $d$ versus $2d-1$
-- statement:
--   Let $p$ be a polynomial in finitely many variables over $\mathbb F_2$ with $d=\deg p>0$. Among formal certificates $H(x,Z)$ with $H(x,0)=0$ and $H(x,x^2+x)=p(x)^2+p(x)$, the minimum joint total degree in inputs and slots is $d$. Restricting to $H=\sum_i Z_i Q_i(x)$ changes the exact minimum to $2d-1$. Both bounds include attainment. This separates linear and unrestricted lifts for the same target, without any restriction on circuit size or intermediate syntactic degree.
-- source:
--   P06, 30 November 2026, Frobenius lift and linear optimality, C11, exact semantic degree statement.

import Definitions.hex_39.hex_0f.Def_P06C11Result

theorem P06C11Theorem {n : ℕ} (p : DifferenceDegree.P (DifferenceDegree.Xs n)) (hp : 0 < p.totalDegree) :
    ((∃ H, DifferenceDegree.isCert p H ∧ H.totalDegree = p.totalDegree) ∧
      ∀ H, DifferenceDegree.isCert p H → p.totalDegree ≤ H.totalDegree) ∧
    ((∃ Q, DifferenceDegree.isCert p (DifferenceDegree.linear Q) ∧
      (DifferenceDegree.linear Q).totalDegree = 2*p.totalDegree - 1) ∧
      ∀ Q, DifferenceDegree.isCert p (DifferenceDegree.linear Q) →
        2*p.totalDegree - 1 ≤ (DifferenceDegree.linear Q).totalDegree) := by sorry
