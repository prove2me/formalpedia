-- Prove2me | Theorems.hex_69.hex_80.Thm_DoubleMoralHazard_Baseline_stage_verification
-- name    : DoubleMoralHazard.Baseline.stage_verification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:19:29.993768+00:00
-- url     : https://prove2.me/theorems/6980dd77-02dd-5bb8-be07-653fd8df85de
-- title:
--   Stage verification inequality (HJB verification, one stage)
-- statement:
--   **Stage verification inequality** (one stage of the HJB verification argument for Proposition 2).
--
--   Let $F$ be concave and differentiable on $[0,\infty)$, with $F(0)=0$ and $F'\ge -1$. Suppose $H(x)=F(x)+x$ is bounded above on $[0,\infty)$ and the HJB drift is nonpositive under the incentive constraints, that is, $\Phi(w,H^u,H^o)\le 0$ whenever $w\ge0$, $H^u\ge R^u$, $pH^u+(1-p)H^o\ge\beta$ and $w+H^o\ge0$.
--
--   Consider a stage window $S_\theta=[0,\theta)$. Let $J^u,J^o\ge0$ be measurable post-event continuation values such that $v\mapsto e^{-(r+\mu)v}(pJ^u(v)+(1-p)J^o(v))$ is integrable on $S_\theta$. Let $W'$ be the no-payment promised utility of the stage,
--   $$W'(t)=\int_{S_\theta\cap[t,\infty)} e^{-(r+\mu)(v-t)}\mu\big(pJ^u(v)+(1-p)J^o(v)\big)\,dv.$$
--   Assume the local incentive constraints hold for almost every $t\in S_\theta$:
--   $$J^u(t)\ge R^u+W'(t),\qquad pJ^u(t)+(1-p)J^o(t)\ge \beta+W'(t).$$
--   Then the principal's stage surplus, with post-event values priced by $H$, is at most $H(W'(0))$:
--   $$\int_{S_\theta} e^{-(r+\mu)t}\Big(\mu\big[p\,(R^u+H(J^u(t)))+(1-p)\,(R^o+H(J^o(t)))\big]-c\Big)\,dt\ \le\ H(W'(0)).$$
--
--   This is the single-stage form of the verification step behind Proposition 2. Iterating it over the stages between observed events bounds the principal's profit by $F$ of the agent's promised utility.
--
--   **Formalization Note.** $\theta\in[0,\infty]$ is an extended nonnegative real. $S_\theta$ and $W'$ are `stageSet` and `Wnp` from the definition file `DoubleMoralHazard_Baseline_StageDefs`. $\Phi$ is the drift `Phi` of (B.7).
-- source:
--   Dynamic Contract Design in the Presence of Double Moral Hazard (mission paper), proof of Proposition 2 (p. 20) via Appendix B.6, (B.7)-(B.16): HJB verification, single-stage form.

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_a8.hex_4e.Def_DoubleMoralHazard_Baseline_HJB
import Definitions.hex_ad.hex_bf.Def_DoubleMoralHazard_Baseline_StageDefs

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set
theorem stage_verification (P : Params) (F : ℝ → ℝ)
    (hPhi : ∀ w Hu Ho : ℝ, 0 ≤ w → P.Ru ≤ Hu → P.beta ≤ P.p * Hu + (1 - P.p) * Ho →
      0 ≤ w + Ho → Phi P F w Hu Ho ≤ 0)
    (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (hF0 : F 0 = 0)
    (M : ℝ) (hM : ∀ x : ℝ, 0 ≤ x → F x + x ≤ M)
    (θ : ENNReal) (Ju Jo : ℝ → ℝ) (hJu : Measurable Ju) (hJo : Measurable Jo)
    (hJu0 : ∀ t, 0 ≤ Ju t) (hJo0 : ∀ t, 0 ≤ Jo t)
    (hint : IntegrableOn (fun v => Real.exp (-((P.r + P.mu) * v)) *
      (P.p * Ju v + (1 - P.p) * Jo v)) (stageSet θ))
    (hIC : ∀ᵐ t ∂volume, t ∈ stageSet θ →
      P.Ru + Wnp P θ Ju Jo t ≤ Ju t ∧
      P.beta + Wnp P θ Ju Jo t ≤ P.p * Ju t + (1 - P.p) * Jo t) :
    ∫ t in stageSet θ, Real.exp (-((P.r + P.mu) * t)) *
      (P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        - P.c) ≤ F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0 := by sorry
end DoubleMoralHazard.Baseline
