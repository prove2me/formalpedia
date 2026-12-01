-- Prove2me | Theorems.hex_cb.hex_11.Thm_BenchmarkTracking_Verification_appendixA_psi_closed_form
-- name    : BenchmarkTracking.Verification.appendixA_psi_closed_form
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T05:20:02.953411+00:00
-- url     : https://prove2.me/theorems/cb11fa06-9242-506f-8788-8f6fe643180c
-- title:
--   Closed form of $\mathbb E\int_0^\infty e^{-\rho s-R^r_s}N^z_sds$ (function $\psi$ of Appendix A)
-- statement:
--   Let the model parameters satisfy the standing assumptions, and let $\rho>0$, $\rho>\mu_Z$ and $\mu_Z>\kappa_2$. On a probability space carrying independent standard Brownian motions $B^0,B^1,B^2$, let $R^r$ be the reflected drifted Brownian motion (3.2) and $N^z$ the geometric Brownian motion
--   $$
--   dN^z_t=\mu_ZN^z_tdt+\varrho_2\sigma_ZN^z_tdB^1_t+\sqrt{1-\varrho_2^2}\,\sigma_ZN^z_tdB^2_t,\qquad N^z_0=z .
--   $$
--   Let $\ell\in(0,1)$ be the positive root (3.12) of (3.11). Then for all $(r,z)\in\mathbb R^2_+$ the second expectation of (3.1) is finite and equals
--   $$
--   \mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}N^z_s\,ds\Big]=\frac{z}{\mu_Z-\kappa_2}\Big(\frac{e^{-\ell r}}\ell-e^{-r}\Big).
--   $$
--
--   Equivalently, $\beta(\kappa_2-\mu_Z)\,\mathbb E[\int_0^\infty e^{-\rho s-R^r_s}N^z_sds]=z\psi(r)$ with $\psi(r)=\beta e^{-r}-\frac\beta\ell e^{-\ell r}$, the function $\psi$ of Appendix A: the bounded solution of the ODE (A.10),
--   $$
--   (\mu_Z-\rho)\psi+\Big(\frac{\alpha^2}2+\kappa_2-\rho\Big)\psi_r+\frac{\alpha^2}2\psi_{rr}-(\mu_Z-\kappa_2)\beta e^{-r}=0,
--   $$
--   with $\psi_r(0)=0$. It is the $z$-part of the explicit form (3.9) in Lemma 3.2.
--
--   **Formalization Note** The expectation is the `lintegral` `expect2`, and the identity is stated in $[0,\infty]$ with `ENNReal.ofReal`; the right-hand side is nonnegative because $\ell<1$, so the identity includes finiteness.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, Appendix A, Sketch of Proof of Lemma 3.2, eq. (A.10) and the formula for psi, pp. 31-32; Lemma 3.2 (3.7), (3.9), (3.12), pp. 9-10

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem appendixA_psi_closed_form {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρZ : M.muZ < ρ) (hZ : M.kappa2 < M.muZ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r z : ℝ, 0 ≤ r → 0 ≤ z →
      expect2 M ρ Pr B r z =
        ENNReal.ofReal (z * (Real.exp (-(M.ell ρ * r)) / M.ell ρ - Real.exp (-r)) /
          (M.muZ - M.kappa2)) := by sorry

end BenchmarkTracking.Verification
