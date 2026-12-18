-- Prove2me | Theorems.hex_9a.hex_3f.Thm_PersuasionStopping_corollary_2_1
-- name    : PersuasionStopping.corollary_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:47.48885+00:00
-- url     : https://prove2.me/theorems/9a3febe0-c706-5e7e-a63b-88a7043453f6
-- title:
--   Corollary 2.1 — optimality of Suspense^{t1}-r^{t2}: necessary conditions (a)-(c), sufficient conditions (a)-(d)
-- statement:
--   In the binary environment on $[0,\bar T]$, $\bar T>t_2$, let $\Psi(t_1,t_2)=\int_{t_1}^{t_2}e^{-s+t_1}h'_r(s)\,ds+e^{-t_2+t_1}h'_\ell(t_2)$ and $0\le t_1<t_2<\mu^{\dagger-1}_{t_1}(0)$ (with $t_1<\mu_0$). If $f^r_{t_1,t_2}$ solves (R), then (a) $\Delta v+\Delta h(t_2)=-h'_\ell(t_2)$; (b) $\Psi(t_1,t_2)\ge h'_r(t_1)$, with equality when $t_1>0$; (c) $h''_r(t_1)\,t_1\le0$ and $h''_\ell(t_2)\le-\Delta h'(t_2)$. Conversely, (a)-(c) together with (d) $h''_\ell(t),h''_r(t)\le0$ for $0\le t<t_1$ and $\max\{h''_\ell(t),0\}\le e^{t-t_1}\big(h'_r(t_1)-\int_{t_1}^te^{-s+t_1}h'_r(s)\,ds\big)-h'_r(t)$ for $t_1\le t\le\bar T$ imply that $f^r_{t_1,t_2}$ solves (R).
--
--   Differences from the source:
--   - reading: "the strategy is optimal" → its belief-time distribution solves (R) for the binary model; reason: the paper works with (R) "for the remainder of the paper" (p. 7); by Lemma 3 this is optimality in (P)
--   - reading: Section 3 fixes no time space → any [0, Tbar] with Tbar > t2; reason: the strategy's support lies in [0, t2]; the necessity proof perturbs t2 both ways
--   - reading: h_ℓ, h_r "differentiable" → twice differentiable on [0, ∞), with h′, h″ given as functions (one-sided derivatives at 0); reason: conditions (c) and (d) use h″
--   - encoding: the normalization v_r ≥ v_ℓ (p. 9) → a hypothesis vl ≤ vr; reason: standing normalization of §3.1
--   - reading: V at μ = 1/2 → the larger of the two action payoffs; reason: the definition of V selects the principal's preferred action among the agent's maximizers (p. 6)
--   - reading: the Suspense^{t1}-r^{t2} strategy → f^r_{t1,t2}: mass t1 at (1, t1), density (1 − t1)e^{t1−t} on belief 1 over (t1, t2), mass (1 − t1)e^{t1−t2} at (μ†_{t1}(t2), t2); reason: derived from the construction (p. 10) by Bayes plausibility; E_f[μ] = μ0 (checked in MODERATION_NOTES)
--   - encoding: 0 ≤ t1 < t2 < μ†⁻¹_{t1}(0) → the same, with μ†⁻¹_{t1}(0) = t1 + log((1 − t1)/(1 − μ0)), and t1 < μ0; reason: for t1 < 1 the printed range already forces t1 < μ0 (μ^L_{t1} > 0); the hypothesis keeps Real.log away from nonpositive arguments
--   - reading: (d) "∀ t < t1", "∀ t ≥ t1" → t ∈ [0, t1) and t ∈ [t1, Tbar]; reason: times of the time space
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Corollary 2.1, p. 12

import Mathlib
import Definitions.hex_5c.hex_d2.Def_PersuasionStopping_Binary

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Corollary 2.1** (Optimality of Suspense-r; arXiv:2406.12278v4, Corollary 2.1, p. 12). In the
binary environment on `[0, Tbar]`, `Tbar > t2`, let
`Ψ(t1, t2) = ∫_{t1}^{t2} e^{−s+t1} h'_r(s) ds + e^{−t2+t1} h'_ℓ(t2)` and
`0 ≤ t1 < t2 < μ†_{t1}⁻¹(0)` (with `t1 < μ0`). If the `Suspense^{t1}-r^{t2}` strategy is optimal
(`f^r_{t1,t2}` solves (R)), then (a) `Δv + Δh(t2) = −h'_ℓ(t2)`, (b) `Ψ(t1, t2) ≥ h'_r(t1)`, with
equality when `t1 > 0`, (c) `h''_r(t1) · t1 ≤ 0` and `h''_ℓ(t2) ≤ −Δh'(t2)`. Conversely, if (a)–(c)
hold and (d) `h''_ℓ(t), h''_r(t) ≤ 0` for `t < t1` and
`max{h''_ℓ(t), 0} ≤ e^{t−t1}(h'_r(t1) − ∫_{t1}^t e^{−s+t1} h'_r(s) ds) − h'_r(t)` for `t ≥ t1`, then
the strategy is optimal. -/
theorem corollary_2_1 (Tbar μ0 vl vr t1 t2 : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ)
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) (hv : vl ≤ vr)
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht1μ : t1 < μ0) (ht2 : t2 < Binary.muDagInv μ0 t1)
    (hT : t2 < Tbar) :
    ((Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fR μ0 t1 t2) →
      vr - vl + (hr t2 - hl t2) = -hl1 t2 ∧
      (hr1 t1 ≤ Binary.psiR hl1 hr1 t1 t2 ∧ (0 < t1 → Binary.psiR hl1 hr1 t1 t2 = hr1 t1)) ∧
      (hr2 t1 * t1 ≤ 0 ∧ hl2 t2 ≤ -(hr1 t2 - hl1 t2))) ∧
    (vr - vl + (hr t2 - hl t2) = -hl1 t2 → (hr1 t1 ≤ Binary.psiR hl1 hr1 t1 t2 ∧ (0 < t1 → Binary.psiR hl1 hr1 t1 t2 = hr1 t1)) → (hr2 t1 * t1 ≤ 0 ∧ hl2 t2 ≤ -(hr1 t2 - hl1 t2)) →
      ((∀ t, 0 ≤ t → t < t1 → hl2 t ≤ 0 ∧ hr2 t ≤ 0) ∧
        ∀ t, t1 ≤ t → t ≤ Tbar →
          max (hl2 t) 0 ≤
            exp (t - t1) * (hr1 t1 - ∫ s in t1..t, exp (-s + t1) * hr1 s) - hr1 t) →
      (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fR μ0 t1 t2)) := by sorry

end PersuasionStopping
