-- Prove2me | Theorems.hex_c1.hex_0f.Thm_OptBins_max_load
-- name    : OptBins.max_load
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:21.204837+00:00
-- url     : https://prove2.me/theorems/c10fc960-4b0c-522e-8a38-0ad9517cd005
-- title:
--   No bin load deviates from the mean (union bound)
-- statement:
--   Throw $n$ balls independently and uniformly into $B\ge1$ bins, $\mu=n/B$, $0\le\delta\le1$. Then $$\Pr_f\big[\exists j\in[B]:\ |\mathrm{load}_f(j)-\mu|>\delta\mu\big]\le 2B\,e^{-\delta^2\mu/3}.$$ This is the overflow event of BigHT (Construction 7.1: $\mu=\log^9\lambda$, abort threshold $0.5\mu$).
-- source:
--   G. Asharov, I. Komargodski, W.-K. Lin, K. Nayak, E. Peserico, E. Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892, Construction 7.1 and Appendix C.3 ("by a Chernoff bound per bin and union bound over the bins")

import Mathlib
import Definitions.hex_57.hex_df.Def_OptBins

namespace OptBins

open OblivCircuit

/-- **No bin deviates (union bound).** Throw `n` balls uniformly into `B ≥ 1` bins,
`μ = n / B`, `0 ≤ δ ≤ 1`. The probability that some bin has load outside
`[(1-δ)μ, (1+δ)μ]` is at most `2B · exp(-δ²μ/3)`. This is the "overflow" event of BigHT
(paper, Construction 7.1: `μ = log⁹ λ`, abort threshold `0.5 · μ`, i.e. `δ = 1/2`). -/
theorem max_load (n B : ℕ) (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    uprob (fun f : Fin n → Fin B =>
        ∃ j, δ * ((n : ℝ) / B) < |(load f j : ℝ) - (n : ℝ) / B|)
      ≤ 2 * B * Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) := by
  sorry

end OptBins
