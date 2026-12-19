-- Prove2me | Theorems.hex_a6.hex_d4.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_cap_tight
-- name    : AutobidInapprox.approx_welfare_loss_le_revenue_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:16:33.963789+00:00
-- url     : https://prove2.me/theorems/a6d4d860-afaf-51a2-a22b-f86cf45c6ce8
-- title:
--   The approximate bound $M(\mathrm{OPT}-\mathrm{Wel})\le(M-1+\beta)\mathrm{Rev}$ is tight
-- statement:
--   This result shows that the cap bound comparing welfare loss with revenue for approximate autobidding equilibria is attained with equality.
--
--   The bound concerns a $\beta$-approximate equilibrium $(m,x)$ on an instance with cap $M$, compared with any allocation $y$:
--
--   $$
--   M\,(\mathrm{Wel}(y)-\mathrm{Wel}(x))\le(M-1+\beta)\,\mathrm{Rev}(x).
--   $$
--
--   **Claim.** For every cap $M\ge1$ and every $\beta\in[0,1)$ there is a valid instance without reserve prices, with two autobidders and two items, together with a $\beta$-approximate autobidding equilibrium $(m,x)$, such that
--
--   1. $\mathrm{Wel}(x)=(1-\beta)M$ and $\mathrm{Rev}(x)=M$;
--   2. $\mathrm{OPT}=(2-\beta)M-(1-\beta)$;
--   3. $M(\mathrm{OPT}-\mathrm{Wel}(x))=(M-1+\beta)\,\mathrm{Rev}(x)$.
--
--   So the constant $M-1+\beta$ cannot be lowered for any pair $(M,\beta)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate welfare-loss/revenue cap bound is tight** (Definition 2.5, p. 9, and the
argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1).
For every cap `M ≥ 1` and every `β ∈ [0, 1)` there is a valid no-reserve instance with two
autobidders and two items and a `β`-approximate autobidding equilibrium `(m, x)` of welfare
`(1 - β) M` and revenue `M`, with optimal welfare `(2 - β) M - (1 - β)`, for which
`M (OPT - Wel(x)) = (M - 1 + β) Rev(x)`. -/
theorem approx_welfare_loss_le_revenue_cap_tight (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      I.welfare x = (1 - β) * M ∧ I.revenue m x = M ∧
      I.optAllocWelfare = (2 - β) * M - (1 - β) ∧
      I.M * (I.optAllocWelfare - I.welfare x) = (I.M - 1 + β) * I.revenue m x := by
  sorry

end AutobidInapprox
