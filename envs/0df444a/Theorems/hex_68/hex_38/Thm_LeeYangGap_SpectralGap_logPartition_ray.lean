-- Prove2me | Theorems.hex_68.hex_38.Thm_LeeYangGap_SpectralGap_logPartition_ray
-- name    : LeeYangGap.SpectralGap.logPartition_ray
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:46.018994+00:00
-- url     : https://prove2.me/theorems/6838a813-ceca-422f-8f4e-87fc33e96b8b
-- title:
--   $\log Z_\epsilon$ is a holomorphic logarithm along rays
-- statement:
--   Fix layer variables $y$ and $R>0$, and suppose $Z_\epsilon(\lambda y)\neq0$ for all $|\lambda|<R$ and that $Z_\epsilon(0)$ is a positive real number. Let $\log Z_\epsilon$ denote the logarithm normalized by its real value at the centre and defined by the radial integral of the logarithmic derivative,
--   $$\log Z_\epsilon(y)=\log Z_\epsilon(0)+\int_0^1\frac{\frac{d}{d\zeta}Z_\epsilon(\zeta y)\big|_{\zeta=t}}{Z_\epsilon(ty)}\,dt.$$
--   Then $\lambda\mapsto\log Z_\epsilon(\lambda y)$ is holomorphic on $|\lambda|<R$ and
--   $$e^{\log Z_\epsilon(\lambda y)}=Z_\epsilon(\lambda y)\qquad(|\lambda|<R).$$
--
--   This makes precise the analytic logarithm $\Phi=\log Z_\epsilon$ used in Lemmas 5 and 7 and Proposition 8 of the source.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 5 (definition of Phi = log Z_eps), Lemma 7, Proposition 8

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem logPartition_ray {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (y : LayerVariables n M)
    (R : ℝ) (hZ : ∀ z : ℂ, ‖z‖ < R → trotterPartition B β M (fun l => z * y l) ≠ 0)
    (h0re : 0 < (trotterPartition B β M 0).re) (h0im : (trotterPartition B β M 0).im = 0) :
    DifferentiableOn ℂ (fun z : ℂ => logPartition B β M (fun l => z * y l)) (Metric.ball 0 R) ∧
    ∀ z : ℂ, ‖z‖ < R →
      Complex.exp (logPartition B β M (fun l => z * y l)) =
        trotterPartition B β M (fun l => z * y l) := by sorry
end LeeYangGap.SpectralGap
