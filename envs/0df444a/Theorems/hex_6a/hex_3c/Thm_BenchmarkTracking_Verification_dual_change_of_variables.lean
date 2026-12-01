-- Prove2me | Theorems.hex_6a.hex_3c.Thm_BenchmarkTracking_Verification_dual_change_of_variables
-- name    : BenchmarkTracking.Verification.dual_change_of_variables
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:44:25.582221+00:00
-- url     : https://prove2.me/theorems/6a3c1895-9e1d-5fa4-823c-a4e5f51cd876
-- title:
--   Theorem 3.1, last step: $\hat u(y,h,z)=l(-\ln\frac y\beta,z)+\psi(-\ln\frac y\beta,h)$ solves the dual problem (2.8)–(2.11) and is strictly convex in $y$
-- statement:
--   Let $\beta>0$ and $\rho\in\mathbb R$. Let $l(r,z)$ be a classical solution on $\mathbb R^2_+$ of the Neumann problem (3.8),
--   $$
--   \frac{\alpha^2}2l_{rr}+\Big(\frac{\alpha^2}2-\rho\Big)l_r+\frac12\sigma_Z^2z^2l_{zz}+\mu_Zzl_z+\kappa_2zl_{rz}+(\kappa_2-\mu_Z)\beta ze^{-r}+\frac{1-p}p\beta^{-\frac p{1-p}}e^{\frac p{1-p}r}=\rho l,\qquad l_r(0,z)=0,
--   $$
--   and let $\psi(r,h)$ be a classical solution on $\mathbb R^2_+$ of the Neumann problem (3.38),
--   $$
--   \frac{\alpha^2}2\psi_{rr}+\Big(\frac{\alpha^2}2-\rho\Big)\psi_r+\frac{\sigma_B^2}2\psi_{hh}-\mu_B\psi_h-\kappa_1\psi_{rh}=\rho\psi,\qquad \psi_r(0,h)=0,\qquad \psi_h(r,0)=\beta e^{-r}.
--   $$
--   Assume moreover that
--   $$
--   l_r+l_{rr}+\psi_r+\psi_{rr}>0\qquad\text{at every }(r,h,z)\text{ with }r>0,\ h,z\ge0 .
--   $$
--   Put $v(r,h,z)=l(r,z)+\psi(r,h)$ and
--   $$
--   \hat u(y,h,z)=v\big(-\ln(y/\beta),h,z\big),\qquad (y,h,z)\in(0,\beta]\times\mathbb R^2_+ .
--   $$
--   Then:
--
--   1. $\hat u$ is a classical solution of the dual PDE (2.8) on $(0,\beta]\times(0,\infty)^2$ with the Neumann conditions $\hat u_y(\beta,h,z)=0$ (2.10) and $\hat u_h(y,0,z)=y$ (2.11);
--   2. for every $(h,z)\in\mathbb R^2_+$, the map $(0,\beta]\ni y\mapsto\hat u(y,h,z)$ is strictly convex.
--
--   This is the deterministic step of the proof of Theorem 3.1: once Lemma 3.2 and Proposition 3.5 show that $v$ solves (3.46), the substitution $y=\beta e^{-r}$ turns (3.46) into the dual problem (2.8)–(2.11), and $\hat u_{yy}=y^{-2}(v_r+v_{rr})$.
--
--   **Formalization Note** Classical solutions are taken in the sense of `IsClassicalSol38`, `IsClassicalSol338` and `IsClassicalSolDual`: $C^2$ on the closed domain, derivatives within $[0,\infty)$ (resp. $(0,\beta]$ in $y$). The dual PDE is required also at $y=\beta$, i.e. at $r=0$, where (3.8) and (3.38) are only assumed for $r>0$; there it follows by continuity of the second derivatives. Only $\beta>0$ is needed among the standing assumptions.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 18, Proof of Theorem 3.1 (eq. (3.46) and the change of variables y = beta e^{-r}); dual problem (2.8), (2.10), (2.11), p. 7; (3.8) p. 9; (3.38) p. 16

import Mathlib
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open Set

namespace BenchmarkTracking.Verification

theorem dual_change_of_variables {d : ℕ} (M : Params d) (hβ : 0 < M.beta) (ρ : ℝ)
    (l ψ : ℝ → ℝ → ℝ) (hl : IsClassicalSol38 M ρ l) (hψ : IsClassicalSol338 M ρ ψ)
    (hpos : ∀ r h z : ℝ, 0 < r → 0 ≤ h → 0 ≤ z →
      0 < pd2₁ l (Ici 0) r z + pd2₁ (pd2₁ l (Ici 0)) (Ici 0) r z +
        pd2₁ ψ (Ici 0) r h + pd2₁ (pd2₁ ψ (Ici 0)) (Ici 0) r h) :
    IsClassicalSolDual M ρ
        (fun y h z => l (-Real.log (y / M.beta)) z + ψ (-Real.log (y / M.beta)) h) ∧
      ∀ h z : ℝ, 0 ≤ h → 0 ≤ z →
        StrictConvexOn ℝ (Ioc 0 M.beta)
          (fun y => l (-Real.log (y / M.beta)) z + ψ (-Real.log (y / M.beta)) h) := by sorry

end BenchmarkTracking.Verification
