-- Prove2me | Theorems.hex_bd.hex_71.Thm_ChoresWMMS_wmms_cost_perturbation
-- name    : ChoresWMMS.wmms_cost_perturbation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:47:57.001124+00:00
-- url     : https://prove2.me/theorems/bd71017c-8181-5aba-bce5-5b409d528bc0
-- title:
--   $v^J_i\le v^I_i\le c\,v^J_i\Rightarrow \mathrm{WMMS}^J_i\le\mathrm{WMMS}^I_i\le c\,\mathrm{WMMS}^J_i$
-- statement:
--   WMMS is monotone in the costs and stable under multiplicative perturbations.
--
--   Let $I$ and $J$ be two instances on the same agents $N$ and items $M$ with the same positive weights $w_k$. Fix an agent $i$ and a constant $c\ge0$, and suppose agent $i$'s costs satisfy
--   $$
--   v^{J}_i(e)\ \le\ v^{I}_i(e)\ \le\ c\,v^{J}_i(e)\qquad\text{for every item }e .
--   $$
--   Then
--   $$
--   \mathrm{WMMS}^{J}_i\ \le\ \mathrm{WMMS}^{I}_i\ \le\ c\,\mathrm{WMMS}^{J}_i .
--   $$
--
--   In the scheduling view of Appendix A.2, this is the job-rounding step of the Hochbaum–Shmoys PTAS. Rounding every job size $v_i(e)$ down to a power of $1+\epsilon$ (take $c=1+\epsilon$) changes $\mathrm{WMMS}_i$, i.e. $w_i$ times the optimal makespan, by at most a factor $1+\epsilon$. Bounds of the same kind drive the instance transformations of Appendix A.1, where valuations are rounded to powers of $2$ ($c=2$).
-- source:
--   arXiv:2510.06581v2, Section 2 (p. 5) definition of WMMS; Appendix A.2 (p. 29) PTAS of [21] Hochbaum & Shmoys (rounding job sizes); Appendix A.1 (pp. 26-28) rounding of valuations.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem wmms_cost_perturbation {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I J : Instance N M) (hw : ∀ k, I.w k = J.w k) (hpos : ∀ k, 0 < I.w k) (i : N) (c : ℝ)
    (hc0 : 0 ≤ c) (hlow : ∀ e, J.v i e ≤ I.v i e) (hup : ∀ e, I.v i e ≤ c * J.v i e) :
    WMMS J i ≤ WMMS I i ∧ WMMS I i ≤ c * WMMS J i := by sorry

end ChoresWMMS
