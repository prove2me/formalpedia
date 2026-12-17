-- Prove2me | Theorems.hex_9e.hex_17.Thm_Young_Hybrid_periodic_growth_prime
-- name    : Young.Hybrid.periodic_growth_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:02.670757+00:00
-- url     : https://prove2.me/theorems/9e175873-c0cf-5720-91b7-035758e16e98
-- title:
--   Growth of Dirichlet series with periodic coefficients summing to zero
-- statement:
--   **Growth of Dirichlet series with periodic coefficients summing to zero**: if $f$ is $N$-periodic with $Σ_{k=1}^N f(k) = 0$, and $L$ is holomorphic on $Re s > -1$ and equals $Σ f(n) n^{-s}$ on $Re s > 1$, then $|L(s)| \le  C (1 + |s|)^2$ on $Re s \ge  -1/2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L307-L351

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem Young.Hybrid.periodic_growth_prime {N : ℕ} (hN : 0 < N) (hf : ∀ n, f (n + N) = f n)
    (h0 : ∑ k ∈ range N, f (k + 1) = 0) {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W)
    (hWU : W ⊆ {s | -1 < s.re}) {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hz₀1 : 1 < z₀.re) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L W) (hLS : ∀ s : ℂ, 1 < s.re → L s = LSeries f s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ W, -1 / 2 ≤ s.re → ‖L s‖ ≤ C * (1 + ‖s‖) ^ 2 := by sorry
