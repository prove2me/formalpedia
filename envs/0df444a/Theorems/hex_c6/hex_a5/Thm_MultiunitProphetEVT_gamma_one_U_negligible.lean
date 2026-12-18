-- Prove2me | Theorems.hex_c6.hex_a5.Thm_MultiunitProphetEVT_gamma_one_U_negligible
-- name    : MultiunitProphetEVT.gamma_one_U_negligible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:22.949068+00:00
-- url     : https://prove2.me/theorems/c6a5f511-cc0c-593c-ab3b-fcf29a43b324
-- title:
--   $U(n)=o\big(n\int_{U(n)}^\infty\bar F\big)$ in $D_1$ with finite mean
-- statement:
--   Let $F\in D_1$ have a finite mean. Write $U(n)=F^{\leftarrow}(1-1/n)$ for the high quantile and $R(x)=\int_x^\infty\bar F(u)\,du$ for the integrated tail. Then
--
--   $$\lim_{n\to\infty}\frac{U(n)}{n\,R(U(n))}=0 .$$
--
--   The quantity $L_n=n\,R(U(n))$ is the common first-order size of the prophet value and of the optimal online value at $\gamma=1$. This lemma says that the contribution of the bulk, of order $U(n)$, is negligible against it.
-- source:
--   Bingham, Goldie and Teugels, Regular Variation (Cambridge University Press, 1987), Proposition 1.5.9b (p. 27); Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 3.1 'otherwise' clause at γ = 1 (mission correction; case left open by the paper's remark on p. 5).

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **`U(n)` is negligible at `γ = 1`.** If `F ∈ D_1` has a finite mean, then
`U(n) = o(n ∫_{U(n)}^∞ F̄)`. -/
theorem gamma_one_U_negligible (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1)) :
    Tendsto (fun n : ℕ => U μ n / (n * ∫ u in Ioi (U μ n), tailF μ u)) atTop (nhds 0) := by sorry

end MultiunitProphetEVT
