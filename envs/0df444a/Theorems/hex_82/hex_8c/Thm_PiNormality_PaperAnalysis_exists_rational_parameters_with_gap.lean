-- Prove2me | Theorems.hex_82.hex_8c.Thm_PiNormality_PaperAnalysis_exists_rational_parameters_with_gap
-- name    : PiNormality.PaperAnalysis.exists_rational_parameters_with_gap
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:28:58.292787+00:00
-- url     : https://prove2.me/theorems/828c4fe0-4517-5873-b13d-f02cd737c463
-- title:
--   A rational choice of parameters giving a positive exponent gap
-- statement:
--   For every real exponent $\nu>1$ there exist positive rational numbers $\theta,A,B,C,\eta$ with $\eta<1$ and $B<1$ such that $$A^2<\theta<A<B<\min(1/C,C\theta),\qquad 1<A/\theta<C,\qquad C\theta<1.$$ They can be chosen so that $$\nu\big(A(1-\eta)-\theta\big)>1-A(1-\eta).$$ This strict inequality leaves room between the arithmetic and analytic determinant estimates.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperAnalysis.lean#L546-L568

import Mathlib

theorem PiNormality.PaperAnalysis.exists_rational_parameters_with_gap (nu : ℝ) (hnu : 1<nu) :
    ∃ theta A B C eta : ℚ,
      0<(theta:ℝ) ∧ (theta:ℝ)<A ∧ (A:ℝ)<B ∧ (B:ℝ)<1 ∧
      (A:ℝ)^2<theta ∧ (B:ℝ) < min (1/(C:ℝ)) ((C:ℝ)*theta) ∧
      1<(A:ℝ)/theta ∧ (A:ℝ)/theta<C ∧ (C:ℝ)*theta<1 ∧
      0<(eta:ℝ) ∧ (eta:ℝ)<1 ∧
      0<nu*((A:ℝ)*(1-(eta:ℝ))-(theta:ℝ))-(1-(A:ℝ)*(1-(eta:ℝ))) := by sorry
