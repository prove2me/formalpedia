-- Prove2me | Theorems.hex_73.hex_e4.Thm_LeeYangGap_SpectralGap_order_schwarz
-- name    : LeeYangGap.SpectralGap.order_schwarz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:42.068671+00:00
-- url     : https://prove2.me/theorems/73e4d17f-eb2b-5ffc-a659-d9ee7ee3ed18
-- title:
--   Maximum-modulus bound for a logarithm vanishing to order d
-- statement:
--   Let $g$ and $\rho$ be holomorphic on the disc $|z|<R$, with $g(0)=0$ and
--   $$e^{g(z)}=1+z^d\rho(z)\qquad(|z|<R).$$
--   If $1\le r<R$ and $|g|\le C$ on the circle $|z|=r$, then
--   $$|g(1)|\le\frac{C}{r^d}.$$
--
--   The hypothesis forces $g$ to vanish to order at least $d$ at the origin, so $g(z)/z^d$ is holomorphic and the maximum modulus principle applies. This is the estimate of Eq. (27) in the proof of Proposition 8.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Proposition 8, Eq. (27)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem order_schwarz (g ρ : ℂ → ℂ) (R r C : ℝ) (d : ℕ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hρ : DifferentiableOn ℂ ρ (Metric.ball 0 R))
    (hg0 : g 0 = 0)
    (hexp : ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (g z) = 1 + z ^ d * ρ z)
    (hr1 : 1 ≤ r) (hrR : r < R) (hC : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ C) :
    ‖g 1‖ ≤ C / r ^ d := by sorry
end LeeYangGap.SpectralGap
