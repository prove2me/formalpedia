-- Prove2me | Theorems.hex_a3.hex_e9.Thm_OptBins_chernoff_load
-- name    : OptBins.chernoff_load
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:17.266422+00:00
-- url     : https://prove2.me/theorems/a3e95f84-d3a9-5a49-9be9-9f30c006c35e
-- title:
--   Multiplicative Chernoff bounds for the load of one bin
-- statement:
--   Throw $n$ balls independently and uniformly into $B\ge1$ bins, let $\mu=n/B$ and $0\le\delta\le1$. For every bin $j$, $$\Pr_f[\mathrm{load}_f(j)\ge(1+\delta)\mu]\le e^{-\delta^2\mu/3}\quad\text{and}\quad\Pr_f[\mathrm{load}_f(j)\le(1-\delta)\mu]\le e^{-\delta^2\mu/2}.$$ These are Mitzenmacher–Upfal Theorems 4.4 and 4.5 for $\mathrm{Binomial}(n,1/B)$, used per bin in the security proof of BigHT (paper Appendix C.3).
-- source:
--   Mitzenmacher–Upfal, Probability and Computing (2005), Theorems 4.4 and 4.5; applied in G. Asharov, I. Komargodski, W.-K. Lin, K. Nayak, E. Peserico, E. Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892, Appendix C.3 (proof of Theorem 7.2)

import Mathlib
import Definitions.hex_57.hex_df.Def_OptBins

namespace OptBins

open OblivCircuit

/-- **Multiplicative Chernoff bounds for one bin.** Throw `n` balls independently and
uniformly into `B ≥ 1` bins and let `μ = n / B`. For `0 ≤ δ ≤ 1` and every bin `j`,
`Pr[load j ≥ (1+δ)μ] ≤ exp(-δ²μ/3)` and `Pr[load j ≤ (1-δ)μ] ≤ exp(-δ²μ/2)`
(Mitzenmacher–Upfal, Theorems 4.4 and 4.5; used in the overflow analysis of BigHT,
paper §7 and Appendix C.3). -/
theorem chernoff_load (n B : ℕ) (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (j : Fin B) :
    uprob (fun f : Fin n → Fin B => (1 + δ) * ((n : ℝ) / B) ≤ (load f j : ℝ))
        ≤ Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) ∧
    uprob (fun f : Fin n → Fin B => (load f j : ℝ) ≤ (1 - δ) * ((n : ℝ) / B))
        ≤ Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 2) := by
  sorry

end OptBins
