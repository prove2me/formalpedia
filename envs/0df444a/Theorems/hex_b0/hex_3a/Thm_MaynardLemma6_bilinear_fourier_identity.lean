-- Prove2me | Theorems.hex_b0.hex_3a.Thm_MaynardLemma6_bilinear_fourier_identity
-- name    : MaynardLemma6.bilinear_fourier_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T13:44:16.540303+00:00
-- url     : https://prove2.me/theorems/b03a979b-ecb0-5d61-abd9-169ee24e1f86
-- title:
--   Maynard’s exact bilinear Fourier–Laplace identity
-- statement:
--   Let $f_1,f_2:\mathbb R\to\mathbb C$ be integrable, and suppose also that $(1+i\xi)f_1(\xi)$ and $(1+i\xi)f_2(\xi)$ are integrable. Put
--
--   $$F_j(t)=\int_{\mathbb R}e^{-(1+i\xi)t}f_j(\xi)\,d\xi.$$
--
--   Then
--
--   $$\int_{\mathbb R}\int_{\mathbb R}
--    \frac{(1+i\xi)(1+i\eta)}{2+i(\xi+\eta)}f_1(\xi)f_2(\eta)
--    \,d\eta\,d\xi
--    =\int_0^\infty F_1'(t)F_2'(t)\,dt.$$
--
--   This is the exact bilinear identity in Maynard's equation (6.15), including the two frequency normalizations $1+i\xi$ and $2+i(\xi+\eta)$. The integrability hypotheses give absolute convergence for the Fubini step and for differentiation under the integral. No positivity, symmetry, compact-support, or large-scale asymptotic assertion is made.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, equations (6.5)–(6.6), p. 9, and (6.15), p. 10.

import Definitions.hex_cf.hex_fe.Def_MaynardLemma6Fourier

set_option autoImplicit false

namespace MaynardLemma6

open MeasureTheory Set

theorem bilinear_fourier_identity (f₁ f₂ : ℝ → ℂ)
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : Integrable (fun ξ : ℝ => frequency ξ * f₁ ξ))
    (hw₂ : Integrable (fun ξ : ℝ => frequency ξ * f₂ ξ)) :
    (∫ ξ : ℝ, ∫ η : ℝ,
      (frequency ξ * frequency η) / pairFrequency ξ η * f₁ ξ * f₂ η) =
      ∫ t : ℝ in Set.Ioi 0,
        deriv (fourierLaplace f₁) t * deriv (fourierLaplace f₂) t := by
  sorry
