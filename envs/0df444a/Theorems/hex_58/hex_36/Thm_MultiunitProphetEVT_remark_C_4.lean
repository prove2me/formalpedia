-- Prove2me | Theorems.hex_58.hex_36.Thm_MultiunitProphetEVT_remark_C_4
-- name    : MultiunitProphetEVT.remark_C_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:34:40.877116+00:00
-- url     : https://prove2.me/theorems/5836978a-fbc6-56f3-a737-07ba6d6f1242
-- title:
--   Remark C.4: in the Gumbel domain $a_n=U(en)-U(n)=o(U(n))$
-- statement:
--   Let $F$ be a distribution on $[0,\infty)$ in the Gumbel domain $D_0$, i.e. $F^n(a_nx+b_n)\to\exp(-e^{-x})$ for some $a_n>0$, $b_n$. Then the auxiliary scale
--
--   $$a_n:=U(en)-U(n),\qquad U(t)=F^{\leftarrow}\Big(1-\frac1t\Big),$$
--
--   is negligible with respect to $U(n)$:
--
--   $$\frac{U(en)-U(n)}{U(n)}\longrightarrow0\qquad(n\to\infty).$$
--
--   This is Remark C.4 of the paper. It shows that the digamma correction $a_n\sum_{r=1}^k(-\psi(r))$ in the $\gamma=0$ case of Theorem 6.10 is of lower order than the leading term $kU(n)$, which is what Theorems 3.1 and 4.1 need at $\gamma=0$.
--
--   **Formalization Note.** Stated as `(U μ (e·n) − U μ n) =o[atTop] (U μ n)`; nonnegativity of the support ($\mu(-\infty,0)=0$) is used, as in the source, through $U\ge0$.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Remark C.4, p. 25 (PDF 44).

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem remark_C_4 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) :
    (fun n : ℕ => U μ (Real.exp 1 * n) - U μ n) =o[atTop] (fun n : ℕ => U μ n) := by sorry

end MultiunitProphetEVT
