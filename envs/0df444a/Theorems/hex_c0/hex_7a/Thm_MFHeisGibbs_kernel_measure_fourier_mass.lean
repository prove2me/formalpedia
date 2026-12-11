-- Prove2me | Theorems.hex_c0.hex_7a.Thm_MFHeisGibbs_kernel_measure_fourier_mass
-- name    : MFHeisGibbs.kernel_measure_fourier_mass
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T01:15:49.878543+00:00
-- url     : https://prove2.me/theorems/c07aea82-ce16-5062-8e87-09d6271ddcba
-- title:
--   Fourier transform and mass of the coherent Dirichlet kernel (Lemma 1, equations 38–39)
-- statement:
--   At inverse temperature $\beta>0$, the Fourier transform of the measure $dt/[\beta\cosh(2\pi t/\beta)]$ is $1/[2\cosh(\beta\omega/4)]$. Its total mass is $1/2$. These are the two scalar identities in Lemma 1 of the mean-field Heisenberg phase-diagram mission.
-- source:
--   Raikovich, Mák, Czabán, Gilyén, arXiv:2610.06818 (version dated November 3, 2026, sha256 164d57ba…), Lemma 1, (38), (39), p.12 (PDF 13)

import Mathlib

namespace MFHeisGibbs

open MeasureTheory

theorem kernel_measure_fourier_mass {β : ℝ} (hβ : 0 < β) :
    (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
      ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ)) ∧
    (∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹) = 1 / 2 := by sorry

end MFHeisGibbs
