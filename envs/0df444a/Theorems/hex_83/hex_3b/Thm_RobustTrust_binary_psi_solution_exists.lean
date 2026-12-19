-- Prove2me | Theorems.hex_83.hex_3b.Thm_RobustTrust_binary_psi_solution_exists
-- name    : RobustTrust.binary_psi_solution_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:09.932888+00:00
-- url     : https://prove2.me/theorems/833bf6b6-09ff-5266-a24d-e863458726b3
-- title:
--   Existence of a solution of the balancing equations (8)–(9)
-- statement:
--   Let $\tau$ be a continuous, strictly positive probability density on $[0,1]$ with mean $\mu_0=\int_0^1 x\,\tau(x)\,dx$, let $V$ be integrable on $[0,1]$ with $V>0$ on $(0,1)$ (in the paper $V=U''$), and let
--   $$b(\underline\mu,\bar\mu)=\frac{\int_{\underline\mu}^{\bar\mu}xV(x)\,dx}{\int_{\underline\mu}^{\bar\mu}V(x)\,dx}\qquad(b(\mu,\mu)=\mu)$$
--   be the cutoff (7). For $\alpha\in(1/2,1)$ put
--   $$\Psi_1(\underline\mu,\bar\mu)=\alpha\int_0^{\underline\mu}(\mu-\underline\mu)\tau(\mu)\,d\mu+(1-\alpha)\int_{b}^{1}(\mu-\underline\mu)\tau(\mu)\,d\mu,$$
--   $$\Psi_2(\underline\mu,\bar\mu)=\alpha\int_{\bar\mu}^{1}(\mu-\bar\mu)\tau(\mu)\,d\mu+(1-\alpha)\int_0^{b}(\mu-\bar\mu)\tau(\mu)\,d\mu,$$
--   with $b=b(\underline\mu,\bar\mu)$. Then there is a point $(\underline\mu,\bar\mu)$ of the rectangle $D=[0,\mu_0]\times[\mu_0,1]$ with
--   $$\Psi_1(\underline\mu,\bar\mu)=\Psi_2(\underline\mu,\bar\mu)=0,\qquad 0<\underline\mu<\bar\mu<1 .$$
--
--   This is the existence half of the characterization of the trust interval in Proposition 1 (for $\alpha\in(1/2,1)$, $\Psi_1=\Psi_2=0$ is equivalent to the balancing equations (8)–(9)); uniqueness in $D$ is [psi_solution_unique_in_D](p2m:theorem/29a155f3-9a8c-5df1-a57f-3e84fad42c9b).
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, proof of Proposition 1 (Appendix A.6), pp. 62-63 (PDF 63-64): existence of a solution of (8)-(9) in D for alpha in [1/2,1)

import Mathlib
import Definitions.hex_f9.hex_01.Def_RobustTrust_Binary_v2
open MeasureTheory Set

namespace RobustTrust

theorem binary_psi_solution_exists (dens V : ℝ → ℝ) (hd : ContinuousOn dens (Icc 0 1))
    (hdp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x) (hd1 : ∫ x in (0 : ℝ)..1, dens x = 1)
    (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < V x)
    (α : ℝ) (hα : α ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ lo hi : ℝ, (lo, hi) ∈ rectD (binPrior dens) ∧ psi1_v2 V dens α lo hi = 0 ∧
      psi2_v2 V dens α lo hi = 0 ∧ 0 < lo ∧ lo < hi ∧ hi < 1 := by sorry

end RobustTrust
