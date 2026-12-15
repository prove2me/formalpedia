-- Prove2me | Theorems.hex_53.hex_56.Thm_Young_Hybrid_hybridLargeSieve
-- name    : Young.Hybrid.hybridLargeSieve
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:01.584406+00:00
-- url     : https://prove2.me/theorems/5356d30e-7d46-5234-a1ce-90d0c741b0e3
-- title:
--   Hybrid large sieve for the family chi*theta
-- statement:
--   **The hybrid large sieve for the family $\chi \theta $.** For $Q, k \ge  1$ and $T \ge  1$, $\int _{-T}^{T} \sum _{q \le  Q, (q,k)=1} (q/\varphi (q)) \sum *_{\chi  mod q} \sum _{\theta  mod k} |\sum _{n=1}^{N} c_n \chi (n) \theta (n) n^{it}|^2 dt \le  3100 (1 + log T) (Q^2kT + N) \sum  |c_n|^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L410-L529

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.hybridLargeSieve (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      3100 * (1 + Real.log T) * ((Q : ℝ) ^ 2 * k * T + N) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by sorry
