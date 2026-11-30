-- Prove2me | Theorems.hex_66.hex_e0.Thm_RGGThreshold_rb_tv_assembly
-- name    : RGGThreshold.rb_tv_assembly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:59.084521+00:00
-- url     : https://prove2.me/theorems/66e0fe57-a5ed-5b7d-aeb6-9b0676668dce
-- title:
--   Total-variation assembly bound
-- statement:
--   Let $X$ be a finite set, $\mu,\nu$ probability vectors on $X$, and suppose $\nu=q+r$ with $q,r\ge0$ and $\sum_x r(x)\le\eta_F$. Let $E\subseteq X$, $f:X\to\mathbb R$ and $\delta\ge0$ be such that $q(x)\le\mu(x)e^{f(x)+\delta}$ for $x\in E$, $\nu(X\setminus E)\le\eta_E$, $\sum_x\mu(x)f(x)^2\le V$, and $\sum_{x\in E}\mu(x)e^{\pm2f(x)}\le M$. Then
--
--   $$\mathrm{TV}(\mu,\nu)\le e^{\delta}\sqrt V\sqrt{2M}+(e^{\delta}-1)+\eta_E+\eta_F .$$
--
--   This is the abstract form of the derivation of Theorem 1.2 from the main estimate: the main term $e^{f}$ is controlled by its second moment and an exponential moment under $\mu$ instead of a deterministic bound on $f$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), proof of Theorem 1.2 from Proposition 2.1, §3, pp.10–11

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_tv_assembly {X : Type*} [Fintype X] (μ ν q r f : X → ℝ) (E : X → Prop)
    [DecidablePred E] (δ V M ηE ηF : ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hν0 : ∀ x, 0 ≤ ν x) (hμ1 : ∑ x, μ x = 1) (hν1 : ∑ x, ν x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hr0 : ∀ x, 0 ≤ r x) (hνqr : ∀ x, ν x = q x + r x)
    (hr : ∑ x, r x ≤ ηF)
    (hE : ∀ x, E x → q x ≤ μ x * Real.exp (f x + δ))
    (hEc : ∑ x, (if E x then 0 else ν x) ≤ ηE)
    (hV : ∑ x, μ x * f x ^ 2 ≤ V)
    (hM1 : ∑ x, (if E x then μ x * Real.exp (2 * f x) else 0) ≤ M)
    (hM2 : ∑ x, (if E x then μ x * Real.exp (-(2 * f x)) else 0) ≤ M)
    (hδ : 0 ≤ δ) :
    IsingLTL.BeliefProp.tvDist μ ν ≤
      Real.exp δ * Real.sqrt V * Real.sqrt (2 * M) + (Real.exp δ - 1) + ηE + ηF := by sorry

end RGGThreshold
