-- Prove2me | Theorems.hex_d7.hex_80.Thm_Young_Hybrid_kernel_identity
-- name    : Young.Hybrid.kernel_identity
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.094144+00:00
-- url     : https://prove2.me/theorems/d780c6f7-8404-5942-8b9d-9de2ed45f216
-- title:
--   Gaussian form of Gallagher's lemma
-- statement:
--   **The Gaussian form of Gallagher's lemma.** With $a = T^2/(2\pi )$, $\int  e^{-\pi  t^2/T^2} |S(t)|^2 dt = (T^2/\pi ) \int  |\sum _n d_n e^{-a (x - \lambda _n)^2}|^2 dx$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Gaussian`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Gaussian.lean#L154-L176

import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid
variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

theorem Young.Hybrid.kernel_identity {T : ℝ} (hT : 0 < T) :
    ∫ t : ℝ, Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 =
      T ^ 2 / Real.pi * ∫ x : ℝ, ‖gaussSum' s d lam (T ^ 2 / (2 * Real.pi)) x‖ ^ 2 := by sorry
