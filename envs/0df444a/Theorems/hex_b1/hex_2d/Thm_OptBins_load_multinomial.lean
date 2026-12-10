-- Prove2me | Theorems.hex_b1.hex_2d.Thm_OptBins_load_multinomial
-- name    : OptBins.load_multinomial
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:17.075678+00:00
-- url     : https://prove2.me/theorems/b12dab81-1c2b-5175-b3c3-1b06ca23f455
-- title:
--   Multinomial law of the bin loads
-- statement:
--   For $B\ge1$ bins and a load vector $L:[B]\to\mathbb N$ with $\sum_jL_j=n$, a uniform throw $f:[n]\to[B]$ satisfies $$\Pr_f[\mathrm{load}_f=L]=\frac{n!}{\prod_jL_j!}\cdot\frac1{B^n},$$ the output distribution of the ideal functionality $\mathcal F^{\text{throw-balls}}_{n,B}$.
-- source:
--   G. Asharov, I. Komargodski, W.-K. Lin, K. Nayak, E. Peserico, E. Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892, Section 4.7 (functionality F^throw-balls, Theorem 4.20)

import Mathlib
import Definitions.hex_57.hex_df.Def_OptBins

namespace OptBins

open OblivCircuit

/-- **Multinomial law of the loads.** For `B ≥ 1` bins and a load vector `L` with
`∑ L = n`, `Pr_f[load f = L] = n! / (∏ⱼ Lⱼ!) / Bⁿ` (the ideal functionality
`F_throw-balls` of paper §4.7). -/
theorem load_multinomial (n B : ℕ) (hB : 0 < B) (L : Fin B → ℕ) (hL : ∑ j, L j = n) :
    uprob (fun f : Fin n → Fin B => load f = L)
      = (n.factorial : ℝ) / (∏ j, ((L j).factorial : ℝ)) / (B : ℝ) ^ n := by
  sorry

end OptBins
