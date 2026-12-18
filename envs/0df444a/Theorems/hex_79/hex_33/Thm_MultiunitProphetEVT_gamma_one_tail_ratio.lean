-- Prove2me | Theorems.hex_79.hex_33.Thm_MultiunitProphetEVT_gamma_one_tail_ratio
-- name    : MultiunitProphetEVT.gamma_one_tail_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:08:49.94664+00:00
-- url     : https://prove2.me/theorems/79331d48-72f4-5e1c-baa5-ed5801b1091f
-- title:
--   $x\bar F(x)=o\big(\int_x^\infty\bar F\big)$ in $D_1$ with finite mean
-- statement:
--   Let $F$ be a distribution with tail $\bar F=1-F$ in the max-domain of attraction $D_1$ of the Fréchet law with index $\gamma=1$, so that $\bar F$ is regularly varying with index $-1$. Suppose $F$ has a finite mean, and write
--
--   $$R(x)=\int_x^\infty \bar F(u)\,du$$
--
--   for the integrated tail. Then
--
--   1. $R(x)>0$ for every $x>0$;
--   2. $\displaystyle\lim_{x\to\infty}\frac{x\,\bar F(x)}{R(x)}=0$.
--
--   This is the boundary case $\rho=-1$ of Karamata's theorem for integrated tails. The integrated tail is slowly varying and dominates $x\bar F(x)$. At $\gamma=1$ with finite mean, this makes the rare very large rewards dominate the prophet value: $\mu_{n,k}\sim nR(U(n))$, while $U(n)=o(nR(U(n)))$.
--
--   **Formalization Note.** $F\in D_1$ is `InD μ (evdCDF 1)`, and the regular variation of $\bar F$ comes from the platform result `frechet_tail_regVar`.
-- source:
--   Bingham, Goldie and Teugels, Regular Variation (Cambridge University Press, 1987), Proposition 1.5.9b (p. 27); boundary case γ = 1 of Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 3.1 'otherwise' clause and Theorem 4.1 (case left open by the paper's remark on p. 5; mission correction).

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Integrated tail at `γ = 1`.** If `F ∈ D_1` has a finite mean, then the integrated tail
`R(x) = ∫_x^∞ F̄` is positive for `x > 0` and `x F̄(x) = o(R(x))` as `x → ∞`. -/
theorem gamma_one_tail_ratio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1)) :
    (∀ x : ℝ, 0 < x → 0 < ∫ u in Ioi x, tailF μ u) ∧
      Tendsto (fun x : ℝ => x * tailF μ x / ∫ u in Ioi x, tailF μ u) atTop (nhds 0) := by sorry

end MultiunitProphetEVT
