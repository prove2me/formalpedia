-- Prove2me | Theorems.hex_9a.hex_59.Thm_LocationPrivacy_step_7
-- name    : LocationPrivacy.step_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:15.936243+00:00
-- url     : https://prove2.me/theorems/9a593b16-03e6-5129-81da-99c3f24943cb
-- title:
--   Step 7 (proof of Proposition 1) — IPS is unbiased for and a.s. convergent to $V(\pi^{f_X})$ (corrected: assumes the Step 6 identity $E[Y(a)\mid X]=E[c(a,\omega)\mid X]$)
-- statement:
--   Let the logged impressions $(X_i,\omega_i,A_i,(Y_i(a))_a)$ be i.i.d., with $A\mid X\sim\pi^D(\cdot\mid X)$, binary potential clicks and observed click $Y_i=Y_i(A_i)$; let $v\ge0$ be the per-click values, $r(a,\omega)=v(a)\Pr(Y(a)=1\mid\omega)$ and $p$ the law of $(X,\omega)$. Let $\pi$ be a fixed measurable deterministic target policy satisfying Overlap (Assumption 1) and Unconfoundedness (Assumption 2), and assume the identity used in Step 6: $E[Y(a)\mid X]=E[c(a,\omega)\mid X]$ almost surely for every $a$ with $v(a)\ne0$ (it holds, for example, when $Y(a)\perp X\mid\omega$). Then for every $N\ge1$ the IPS estimator $\hat V_N(\pi)$ is integrable with $\mathbb E[\hat V_N(\pi)]=V(\pi)$, and $\hat V_N(\pi)\to V(\pi)$ almost surely.
--
--   Differences from the source:
--   - correction: Step 6 (PDF 47) asserts $v(a)E[Y(a)\mid X=x]=v(a)\sum_\omega\Pr(Y=1\mid a,\omega)q_x(\omega)$, which no assumption implies → added hypothesis `ClickMeanThroughType`: $E[Y(a)\mid X]=E[c(a,\omega)\mid X]$ a.s. for every $a$ with $v(a)\ne0$ (the Step 6 identity itself; implied by $Y(a)\perp X\mid\omega$); reason: the proof uses exactly this identity, and the claim fails without it; excluded case / counterexample: singleton $\Omega$, $X$ uniform on $\{0,1\}$, $\mathcal A=\{0,1\}$, $v\equiv1$, $Y(a)=\mathbb 1[X=a]$, uniform logging: $r\equiv1/2$ so $V(\pi)=V_X=1/2$, yet the IPS mean for $\pi(x)=x$ is $1$
--   - reading: $r(a,\omega)=\Pr(Y=1\mid A=a,\omega)\,v(a)$ (p. 16) → $r(a,\omega)=v(a)\,c(a,\omega)$ with $c(a,\omega_0)$ a version of $\Pr(Y(a)=1\mid\omega)$ (potential outcomes); reason: Step 6 (PDF 47) uses it in this form; conditioning on the event $A=a$ would need an independence the paper never states
--   - generalization: the target policy $\pi^{f_X}(x)=\arg\max_a \hat f_X(a,x)$ (§5.3) or $\arg\max_a v(a)\hat f_X(a,x)$ (Assumption 3), fixed w.r.t. the evaluation sample → any fixed measurable deterministic policy $\pi:\mathcal X\to\mathcal A$ satisfying the stated assumptions; reason: both printed definitions are fixed measurable policies once $\hat f_X$ is fixed, so the statement specializes to the whole printed claim
--   - reading: $Y(a)\perp A\mid X$; i.i.d. impressions $(X_i,A_i,Y_i)$ with $A\mid X\sim\pi^D(\cdot\mid X)$ and $Y=Y(A)$ → i.i.d. records $(X_i,\omega_i,A_i,(Y_i(a))_a)$ (`IsLoggingDGP`), law of $(X_0,A_0)$ equal to $P_{X_0}\otimes\pi^D$, $Y_i:=Y_i(A_i)$; conditional independence via conditional expectations of indicators, stated for impression $0$; reason: Step 1 samples impressions i.i.d. from the logging DGP of a potential-outcomes model, read as i.i.d. unit records with the latent type and potential clicks included (the standard sampling assumption); the i.i.d. hypothesis transfers every one-impression property to all impressions
--   - encoding: Overlap: for all $x,a$, $\pi^{f_X}(a\mid x)>0\Rightarrow\pi^D(a\mid x)>0$ → $\pi^D(\pi(x)\mid x)>0$ for all $x$; reason: for a deterministic policy $\pi(a\mid x)=\mathbb 1[a=\pi(x)]$; same condition
--   - encoding: $\mathbb E[\hat V]$ for the estimator $\frac1N\sum_{i=1}^N$ → for every $N\ge1$, $\hat V_N$ is integrable and $\int\hat V_N\,dP$ equals the target; impressions indexed $0,\dots,N-1$; reason: the expectation must exist; $N=0$ has no estimator; index shift only
-- source:
--   Mosaffa and Rafieian, The Privacy–Utility Trade-Off of Location Tracking in Ad Personalization, arXiv:2603.12374v1, Step 7 of the proof of Proposition 1, Appendix C.1, p. xii (PDF 48)

import Mathlib
import Definitions.hex_8d.hex_2a.Def_LocationPrivacy_DecisionProblem
import Definitions.hex_61.hex_ff.Def_LocationPrivacy_LoggingModel

open MeasureTheory ProbabilityTheory Filter Topology

namespace LocationPrivacy

/-- **Step 7 of the proof of Proposition 1** (Mosaffa and Rafieian, arXiv:2603.12374v1, Appendix C.1, p. xii,
PDF 48), corrected: "Combining Steps 1–6, `𝔼[V̂(π^{fX})] = V(π^{fX})`,
`V̂(π^{fX}) →a.s. V(π^{fX})`."

Let the logged impressions `(X_i, ω_i, A_i, (Y_i(a))_a)` be i.i.d. with `A | X ∼ π^D(· | X)`,
binary potential clicks and observed click `Y_i = Y_i(A_i)`; let `v ≥ 0` be the per-click values
and `r(a, ω) = v(a) Pr(Y(a) = 1 | ω)` the click reward, `p` the law of `(X, ω)`. Let `π` be a fixed
measurable deterministic target policy satisfying Overlap (Assumption 1) and Unconfoundedness
(Assumption 2), and assume the identity of Step 6, `E[Y(a) | X] = E[c(a, ω) | X]` a.s. for every `a`
with `v(a) ≠ 0` (implied by `Y(a) ⊥ X | ω`). Then for every
`N ≥ 1` the IPS estimator from the first `N` impressions is integrable with
`𝔼[V̂_N(π)] = V(π)`, and `V̂_N(π) → V(π)` almost surely as `N → ∞`.

**Formalization Note.** The Step 6 identity `v(a) E[Y(a) | X = x] = v(a) ∑_ω Pr(Y = 1 | a, ω) q_x(ω)`
(`ClickMeanThroughType`) is the declared correction: no assumption of the paper implies it, and
without it the statement fails (singleton `Ω`, `X`
uniform on `{0, 1}`, `Y(a) = 𝕀[X = a]`, uniform logging: `V(π) = 1/2` but the IPS mean of
`π(x) = x` is `1`). `π` is a fixed function, so it does not depend on the evaluation sample. -/
theorem step_7 {S 𝒳 Ω A : Type*} [MeasurableSpace S] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure S) (X : ℕ → S → 𝒳) (W : ℕ → S → Ω) (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ)
    (πD : Kernel 𝒳 A) (c : A → Ω → ℝ) (v : A → ℝ) (π : 𝒳 → A)
    (hdgp : IsLoggingDGP P X W Act Yp πD c) (hv : ∀ a, 0 ≤ v a) (hπ : Measurable π)
    (h_overlap : Overlap πD π) (h_unconf : Unconfounded P X Act Yp)
    (h_type : ClickMeanThroughType P X W Yp v c) :
    (∀ N : ℕ, 0 < N →
        Integrable (ipsEstimator π πD v X Act Yp N) P ∧
          ∫ s, ipsEstimator π πD v X Act Yp N s ∂P = value (jointLaw P X W) (clickReward v c) π) ∧
      ∀ᵐ s ∂P, Tendsto (fun N => ipsEstimator π πD v X Act Yp N s) atTop
        (𝓝 (value (jointLaw P X W) (clickReward v c) π)) := by sorry

end LocationPrivacy
