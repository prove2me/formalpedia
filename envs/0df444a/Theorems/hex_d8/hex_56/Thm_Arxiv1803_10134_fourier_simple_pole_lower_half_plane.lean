-- Prove2me | Theorems.hex_d8.hex_56.Thm_Arxiv1803_10134_fourier_simple_pole_lower_half_plane
-- name    : Arxiv1803_10134.fourier_simple_pole_lower_half_plane
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-01T20:21:42.968306+00:00
-- url     : https://prove2.me/theorems/d8564e57-9de9-5fd6-bf27-85a4a4ff1cf5
-- title:
--   Causal Fourier transform of a simple pole in the lower half-plane
-- statement:
--   For any real frequency $a \in \mathbb{R}$, positive half-width $b > 0$, and positive time $t > 0$, the symmetric principal-value inverse Fourier transform of the simple lower-half-plane pole $(\omega - a + ib)^{-1}$ evaluates to
--
--   $$\lim_{T \to +\infty} \frac{1}{2\pi} \int_{-T}^{T} \frac{e^{-i\omega t}}{(\omega - a) + ib}\, d\omega = -i\, e^{-iat - bt}.$$
-- source:
--   Skipetrov and Beltukov, Anderson transition for elastic waves in three dimensions, arXiv:1803.10134v3 (2018), Section III A, eqs. (16)-(18), PDF p. 5 (Fourier transform of a single quasi-mode resonance)

import Mathlib

open Complex MeasureTheory Filter Topology

namespace Arxiv1803_10134

theorem fourier_simple_pole_lower_half_plane (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    Tendsto (fun T : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ om in (-T)..T, cexp (-(I * (om : ℂ) * (t : ℂ))) /
          (((om - a : ℝ) : ℂ) + I * (b : ℂ)))
      atTop (𝓝 (-I * cexp (-(I * (a : ℂ) * (t : ℂ)) - (b : ℂ) * (t : ℂ)))) := by sorry

end Arxiv1803_10134
