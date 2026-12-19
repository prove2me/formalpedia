-- Prove2me | Theorems.hex_c5.hex_21.Thm_AutobidInapprox_welfare_loss_eq_revenue_iff
-- name    : AutobidInapprox.welfare_loss_eq_revenue_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:56:33.524249+00:00
-- url     : https://prove2.me/theorems/c521eb18-7a77-5820-8c32-2ce9ed3bc18b
-- title:
--   Equality in $\mathrm{OPT}-\mathrm{Wel}\le\mathrm{Rev}$ holds iff $\mathrm{Rev}=0$
-- statement:
--   This result describes exactly when the key inequality behind Proposition 2.6 is tight.
--
--   Consider an instance without reserve prices, with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$, and let $(m,x)$ be an autobidding equilibrium (Definition 2.1). The proof of Proposition 2.6 rests on the bound
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\le\mathrm{Rev}(m,x).
--   $$
--
--   **Claim.**
--
--   1. Equality holds if and only if $\mathrm{Rev}(m,x)=0$;
--   2. if $\mathrm{Rev}(m,x)=0$, the equilibrium is welfare-optimal: $\mathrm{Wel}(x)=\sup_{x^\ast}\mathrm{Wel}(x^\ast)$.
--
--   Hence the welfare-loss bound is never attained by an equilibrium with positive revenue. In that case the loss is strictly smaller than the revenue, and equality occurs only in the degenerate case where nothing is paid and nothing is lost.
--
--   **Formalization Note** The proof combines the weak and strict forms of the bound with the nonnegativity of the welfare loss.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Equality case of the welfare-loss bound of Proposition 2.6** (arXiv:2602.09110v1, p. 9, and its
proof in Section A.1, p. 26). In an autobidding equilibrium `(m, x)` of a no-reserve instance with
nonnegative values, the inequality `sup_{x*} Wel(x*) - Wel(x) ≤ Rev(m, x)` holds with equality if and
only if the revenue is `0`; and in that case the equilibrium is welfare-optimal,
`Wel(x) = sup_{x*} Wel(x*)`. -/
theorem welfare_loss_eq_revenue_iff {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    (I.optAllocWelfare - I.welfare x = I.revenue m x ↔ I.revenue m x = 0) ∧
    (I.revenue m x = 0 → I.welfare x = I.optAllocWelfare) := by
  sorry

end AutobidInapprox
