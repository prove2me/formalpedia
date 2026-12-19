-- Prove2me | Theorems.hex_b9.hex_e9.Thm_TriangularCLT_lyapunov_clt_iid_rows
-- name    : TriangularCLT.lyapunov_clt_iid_rows
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:10.147553+00:00
-- url     : https://prove2.me/theorems/b9e9ceb4-8626-5469-bc79-020a5a34cc3a
-- title:
--   Lyapunov CLT for triangular arrays with i.i.d. rows
-- statement:
--   **Lyapunov central limit theorem for triangular arrays with i.i.d. rows.**
--
--   Let $X_0,X_1,\dots$ be independent random elements of a measurable space $E$, all with law $\mu$, and for each $n$ let $f_n:E\to\mathbb R$ be measurable. Fix $\zeta\in(0,1]$ and assume that, for all large $n$, $|f_n|^{2+\zeta}$ is $\mu$-integrable and $\int f_n\,d\mu=0$. If
--
--   $$
--   n\int f_n^2\,d\mu\ \longrightarrow\ v
--   \qquad\text{and}\qquad
--   n\int |f_n|^{2+\zeta}\,d\mu\ \longrightarrow\ 0 ,
--   $$
--
--   then the row sums converge in distribution to a centred normal law:
--
--   $$
--   S_n=\sum_{i=0}^{n-1} f_n(X_i)\ \xrightarrow{d}\ N(0,v).
--   $$
--
--   The row variables $f_n(X_0),\dots,f_n(X_{n-1})$ are i.i.d. for each $n$, but their law may change with $n$. This is the case of kernel-localized averages in nonparametric statistics, where $f_n(x)=(nh_n)^{-1/2}\,\psi_{h_n}(x)$ with a bandwidth $h_n\to0$. The second condition is Lyapunov's condition of order $2+\zeta$, and $v\ge0$ is automatic.
--
--   **Formalization Note.** Convergence in distribution is Mathlib's `TendstoInDistribution` with limit law `gaussianReal 0 v.toNNReal`. The integrability and centring hypotheses are only required eventually in $n$.
-- source:
--   Lyapunov central limit theorem for triangular arrays; P. Billingsley, Probability and Measure (3rd ed., 1995), Theorem 27.3 (Lyapunov) p. 362, specialised to i.i.d. rows; used in Singh-Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, proof of Theorem 2, step i, pp. 66-68.

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace TriangularCLT

theorem lyapunov_clt_iid_rows {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ)
    (hind : iIndepFun X P) (f : ℕ → E → ℝ) (hf : ∀ n, Measurable (f n))
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hmom : ∀ᶠ n in atTop, Integrable (fun x => |f n x| ^ (2 + ζ)) μ)
    (hint : ∀ᶠ n in atTop, Integrable (f n) μ)
    (hsq : ∀ᶠ n in atTop, Integrable (fun x => f n x ^ 2) μ)
    (hmean : ∀ᶠ n in atTop, ∫ x, f n x ∂μ = 0) (v : ℝ)
    (hvar : Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 v))
    (hlyap : Tendsto (fun n : ℕ => (n : ℝ) * ∫ x, |f n x| ^ (2 + ζ) ∂μ) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ i ∈ Finset.range n, f n (X i ω)) atTop id
      (fun _ => P) (gaussianReal 0 v.toNNReal) := by sorry

end TriangularCLT
