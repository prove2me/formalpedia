-- Prove2me | Theorems.hex_c1.hex_2b.Thm_BenchmarkTracking_Verification_ell_quadratic_root
-- name    : BenchmarkTracking.Verification.ell_quadratic_root
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:19:57.839158+00:00
-- url     : https://prove2.me/theorems/c12b1702-9e38-5f90-a4f4-fac155e2ea97
-- title:
--   $\ell$ of (3.12) solves (3.11) and $0<\ell<1$
-- statement:
--   Let the model parameters satisfy the standing assumptions (in particular $\mu\neq0$ and $\sigma$ invertible, so that $\alpha=(\mu^\top(\sigma\sigma^\top)^{-1}\mu)^{1/2}>0$), and suppose
--   $$
--   \mu_Z>\kappa_2,\qquad \rho>\mu_Z .
--   $$
--   Let $\ell$ be the constant (3.12),
--   $$
--   \ell=\frac{-(\rho-\kappa_2-\tfrac12\alpha^2)+\sqrt{(\rho-\kappa_2-\tfrac12\alpha^2)^2+2\alpha^2(\rho-\mu_Z)}}{\alpha^2}.
--   $$
--   Then $\ell$ is a root of the quadratic equation (3.11),
--   $$
--   \tfrac12\alpha^2\ell^2+\big(\rho-\kappa_2-\tfrac12\alpha^2\big)\ell+\mu_Z-\rho=0,
--   $$
--   and $0<\ell<1$.
--
--   The positivity $\ell>0$ is the claim printed in (3.12); the bound $\ell<1$ is the one used in the estimates (4.54)–(4.55) of the proof of Theorem 4.1. Both follow from the sign of the quadratic at $0$ (namely $\mu_Z-\rho<0$) and at $1$ (namely $\mu_Z-\kappa_2>0$).
--
--   **Formalization Note** $\ell$ is the definition `Params.ell`; the hypothesis $\rho>\mu_Z$ makes the discriminant positive.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 10, eq. (3.11)-(3.12); the bound ell<1 is stated on p. 26 before (4.55)

import Mathlib
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model

open Set

namespace BenchmarkTracking.Verification

theorem ell_quadratic_root {d : ℕ} (M : Params d) (hM : M.Standing) (hZ : M.kappa2 < M.muZ)
    (ρ : ℝ) (hρ : M.muZ < ρ) :
    M.alpha ^ 2 / 2 * M.ell ρ ^ 2 + (ρ - M.kappa2 - M.alpha ^ 2 / 2) * M.ell ρ + M.muZ - ρ = 0 ∧
      0 < M.ell ρ ∧ M.ell ρ < 1 := by sorry

end BenchmarkTracking.Verification
