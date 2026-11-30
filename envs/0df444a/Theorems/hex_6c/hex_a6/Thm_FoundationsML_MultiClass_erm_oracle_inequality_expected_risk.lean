-- Prove2me | Theorems.hex_6c.hex_a6.Thm_FoundationsML_MultiClass_erm_oracle_inequality_expected_risk
-- name    : FoundationsML.MultiClass.erm_oracle_inequality_expected_risk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:27:44.031717+00:00
-- url     : https://prove2.me/theorems/6ca62fa2-c2a6-50c3-a016-7808e968930c
-- title:
--   ERM oracle inequality: $\mathbb E\,R(\hat f)\le R(g)+2\,\mathbb E\,\Delta$ (Zhang, proof of Theorem 20)
-- statement:
--   This is the oracle inequality in the proof of Theorem 20 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 5). It turns a uniform deviation bound for the empirical risk into an excess-risk bound for the empirical risk minimizer.
--
--   **Setting.**
--
--   - $(\Omega,\mu)$ is a probability space modelling the random training sample $Q_n$.
--   - $C$ is a class of predictors (Zhang's $C_n=H_{A_n,K}\cap B_\Omega$).
--   - $R(f)=\mathbb E_{X,Y}\Psi_Y(f(X))$ is the true surrogate risk.
--   - $\hat R_\omega(f)=\frac1n\sum_i\Psi_{Y_i}(f(X_i))$ is the empirical risk on the sample $\omega$.
--   - $\hat f(\omega)\in C$ is an empirical risk minimizer over $C$, Zhang's estimator (6): $\hat R_\omega(\hat f(\omega))\le\hat R_\omega(g)$ for all $g\in C$.
--   - $\Delta(\omega)$ dominates the uniform deviation on the sample, $\sup_{f\in C}|\hat R_\omega(f)-R(f)|\le\Delta(\omega)$. Lemma 19 bounds $\mathbb E\,\Delta\le C\sqrt K\gamma_AA\ln^{3/2}n/\sqrt n$.
--
--   **Statement.** If $\omega\mapsto R(\hat f(\omega))$ and $\Delta$ are integrable, then for every $g\in C$,
--   $$
--   \mathbb E_{Q_n}\,R(\hat f)\ \le\ R(g)+2\,\mathbb E_{Q_n}\Delta .
--   $$
--
--   Taking $g=f^{(n)}$, the risk minimizer over $C_n$, and inserting Lemma 19 gives Zhang's display
--   $$
--   \mathbb E_{Q_n}\mathbb E_{X,Y}\Psi_Y(\hat f(X))\le\mathbb E_{X,Y}\Psi_Y(f^{(n)}(X))+2C\sqrt K\gamma_{A_n}A_n\frac{\ln^{3/2}n}{\sqrt n}.
--   $$
--
--   **Formalization Note.** Measurability of $\omega\mapsto R(\hat f(\omega))$ and of the supremum is not automatic. It is packaged into the integrability hypotheses, and the supremum is replaced by any integrable pointwise majorant $\Delta$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1243, proof of Theorem 20 (first display, combining (6) with Lemma 19)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory

theorem erm_oracle_inequality_expected_risk {Ω F : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Set F) (R : F → ℝ) (Remp : Ω → F → ℝ) (Δ : Ω → ℝ) (fhat : Ω → F)
    (hfhatC : ∀ ω, fhat ω ∈ C)
    (hERM : ∀ ω, ∀ g ∈ C, Remp ω (fhat ω) ≤ Remp ω g)
    (hdev : ∀ ω, ∀ f ∈ C, |Remp ω f - R f| ≤ Δ ω)
    (hRint : Integrable (fun ω => R (fhat ω)) μ) (hΔint : Integrable Δ μ) :
    ∀ g ∈ C, ∫ ω, R (fhat ω) ∂μ ≤ R g + 2 * ∫ ω, Δ ω ∂μ := by sorry

end FoundationsML.MultiClass
