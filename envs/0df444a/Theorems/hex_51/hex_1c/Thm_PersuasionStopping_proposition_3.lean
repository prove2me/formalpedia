-- Prove2me | Theorems.hex_51.hex_1c.Thm_PersuasionStopping_proposition_3
-- name    : PersuasionStopping.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:46.597119+00:00
-- url     : https://prove2.me/theorems/511cd128-9328-5124-9110-addfc6e8ed40
-- title:
--   Proposition 3 — completeness: complements give an optimal Suspense-ℓ with t1, t2 decreasing in Δv; substitutes give Suspense-r or Inconclusive-r
-- statement:
--   In the binary environment, let $h_\ell,h_r$ be concave and the time space $[0,\bar T]$ with $\bar T\ge\log2+1/2$.
--   1. (Complements) If $\Delta h'(t)>0$ for all $t\ge0$, there are functions $t_1(\cdot),t_2(\cdot)$, weakly decreasing on $(0,\infty)$, such that for all $v_\ell<v_r$, with $\Delta v=v_r-v_\ell$: $0\le t_1(\Delta v)<\mu_0$, either $t_1(\Delta v)<t_2(\Delta v)$ or $t_1(\Delta v)=t_2(\Delta v)=0$, $t_2(\Delta v)\le\mu^{*-1}_{t_1(\Delta v)}(1)$, and the generalized Suspense$^{t_1}$-$\ell^{t_2}$ distribution $f^\ell_{t_1(\Delta v),t_2(\Delta v)}$ solves (R).
--   2. (Substitutes) If $\Delta h'(t)<0$ for all $t\ge0$, then for all $v_\ell<v_r$ there are $t_1,t_2$ with $0\le t_1<\mu_0$ such that either $t_1<t_2\le\mu^{\dagger-1}_{t_1}(0)$ and $f^r_{t_1,t_2}$ solves (R), or ($t_1<t_2$ or $t_1=t_2=0$) and the Suspense$^{t_1}$-Inconclusive-$r^{t_2}$ distribution $f^{Ir}_{t_1,t_2}$ solves (R).
--
--   Differences from the source:
--   - reading: "the strategy is optimal" → its belief-time distribution solves (R) for the binary model; reason: the paper works with (R) "for the remainder of the paper" (p. 7); by Lemma 3 this is optimality in (P)
--   - reading: h_ℓ, h_r "differentiable" → twice differentiable on [0, ∞), with h′, h″ given as functions (one-sided derivatives at 0); reason: conditions (c) and (d) use h″
--   - reading: V at μ = 1/2 → the larger of the two action payoffs; reason: the definition of V selects the principal's preferred action among the agent's maximizers (p. 6)
--   - reading: "Suspense" strategies in Proposition 3 → the generalized Suspense strategies of §C.5, corners included (t1 = t2 = 0, the static split; t2 = μ*⁻¹_{t1}(1)); reason: the proof ends at these corners (pp. 42-43)
--   - reading: "t1, t2 are decreasing in ∆v" → a selection t1(∆v), t2(∆v) of optimal parameters, each weakly decreasing on ∆v ∈ (0, ∞), with h_ℓ, h_r, μ0 fixed; reason: optimality in (R) depends on v_ℓ, v_r only through ∆v; the proof does not argue monotonicity (moderator question)
--   - reading: Suspense^{t1}-Inconclusive-r^{t2} "defined analogously" → f^{Ir}_{t1,t2}: mass 1 − q at (μ^R_{t1}, t1), density q e^{t1−t} on belief 1 over (t1, t2), mass q e^{t1−t2} at (0, t2), q = (1 − 2μ0 + t1)/(2e^{−t2+t1} − 1); reason: the mirror of Inconclusive-ℓ with μ0 < 1/2 kept: Bayes plausibility and the agent's indifference at time 0 as in footnote 11; at t1 = t2 = 0 it is the static split {0, 1/2}
--   - reading: the time space (not specified) → any [0, Tbar] with Tbar ≥ log 2 + 1/2; reason: every candidate stops by t1 + log 2 < μ0 + log 2 < log 2 + 1/2 (μ*⁻¹, μ†⁻¹ ≤ log 2; Inconclusive-r needs t2 − t1 < log 2)
--   - reading: ∆h′ > 0, ∆h′ < 0 → at every t ≥ 0; reason: pointwise on the time axis
--   - encoding: "there exist t1 and t2" → the parameters with their ranges (0 ≤ t1 < μ0, t1 < t2 or the corner, t2 within the strategy's domain); reason: excludes degenerate parameter values that are not strategies of §3.2/§C.5
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Proposition 3, p. 42

import Mathlib
import Definitions.hex_5c.hex_d2.Def_PersuasionStopping_Binary

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Proposition 3** (arXiv:2406.12278v4, Proposition 3, p. 42). In the binary environment, if `h_ℓ`
and `h_r` are concave and `Δv > 0`, then:
1. (Complements) if `Δh' > 0`, there exist `t1` and `t2` such that the `Suspense^{t1}-ℓ^{t2}`
   strategy is optimal; moreover, `t1, t2` are decreasing in `Δv`;
2. (Substitutes) if `Δh' < 0`, there exist `t1` and `t2` such that either the `Suspense^{t1}-r^{t2}`
   strategy or the `Suspense^{t1}-Inconclusive-r^{t2}` strategy is optimal.
The time space is any `[0, Tbar]` with `Tbar ≥ log 2 + 1/2`, which contains the support of every
candidate; "Suspense" includes the corners of §C.5 (`t1 = t2 = 0`, the static split). -/
theorem proposition_3 (μ0 Tbar : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ)
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) (hT : log 2 + 1 / 2 ≤ Tbar)
    (hcl : ConcaveOn ℝ (Ici 0) hl) (hcr : ConcaveOn ℝ (Ici 0) hr) :
    ((∀ t, 0 ≤ t → 0 < hr1 t - hl1 t) →
      ∃ T1 T2 : ℝ → ℝ, AntitoneOn T1 (Ioi 0) ∧ AntitoneOn T2 (Ioi 0) ∧
        ∀ vl vr : ℝ, vl < vr →
          0 ≤ T1 (vr - vl) ∧ (T1 (vr - vl) < T2 (vr - vl) ∨ (T1 (vr - vl) = 0 ∧ T2 (vr - vl) = 0)) ∧
          T1 (vr - vl) < μ0 ∧ T2 (vr - vl) ≤ Binary.muStarInv μ0 (T1 (vr - vl)) ∧
          (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 (T1 (vr - vl)) (T2 (vr - vl)))) ∧
    ((∀ t, 0 ≤ t → hr1 t - hl1 t < 0) →
      ∀ vl vr : ℝ, vl < vr → ∃ t1 t2 : ℝ, 0 ≤ t1 ∧ t1 < μ0 ∧
        ((t1 < t2 ∧ t2 ≤ Binary.muDagInv μ0 t1 ∧
            (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fR μ0 t1 t2)) ∨
          ((t1 < t2 ∨ (t1 = 0 ∧ t2 = 0)) ∧
            (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fIR μ0 t1 t2)))) := by sorry

end PersuasionStopping
