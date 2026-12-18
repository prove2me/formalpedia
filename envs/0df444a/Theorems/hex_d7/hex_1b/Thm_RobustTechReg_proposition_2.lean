-- Prove2me | Theorems.hex_d7.hex_1b.Thm_RobustTechReg_proposition_2
-- name    : RobustTechReg.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:50.877712+00:00
-- url     : https://prove2.me/theorems/d71bb705-9748-5b25-a36b-138f55a84c70
-- title:
--   Proposition 2 — a diffuse Bayesian prior forces hard limits as L → ∞ (corrected: interior prior)
-- statement:
--   **Proposition 2** (precise version, Online Appendix V). In the setting of Example 1 (principal CRRA with risk aversion $\gamma_P>0$ over consumption $c(1,l)=e^{al}$, $c(0,l)=e^{-bl}$, $a,b>0$; no principal learning), let the agent have CRRA preference $u(\theta,l)=\lambda^{1-\gamma}c(\theta,l)^{1-\gamma}/(1-\gamma)$, $\gamma\in[0,\gamma_P]$, and learn from the Lévy signal $dX_l=\theta\,dl+\sigma\,dB_l+J\,dN_l$ ($\sigma\ge0$, $N$ Poisson with intensity $\lambda_\theta\ge0$ in state $\theta$, $\lambda_0\ne\lambda_1$). If the regulator's prior $f$ over $\langle(\lambda,\gamma),(\sigma,\lambda_0,\lambda_1)\rangle$ is diffuse (fully supported on the parameter space) and $0<\mu_0<1$, then for all sufficiently large $L$, every mechanism $\varphi\in\Phi$ on $[0,L]$ attaining $\sup_{\varphi\in\Phi}\int E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]\,df$ imposes a hard limit: $\varphi_l=+\infty$ a.s. for all $l>\bar l$, for some $\bar l<L$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: the diffuse-prior claim for every prior µ₀ of the state → 0 < µ₀ < 1; reason: for µ₀ = 1 every agent develops to L under φ = 0, which attains the Bayesian optimum V(1,L) with no hard limit; for µ₀ = 0 every agent stops at 0 under φ = 0, again optimal with no hard limit
--   - reading: Proposition 2 is labelled "Informal"; "diffuse" is made precise in Online Appendix V → the CRRA × Lévy class of Online Appendix V with a prior fully supported on {λ > 0, γ ∈ [0,γ_P], σ ≥ 0, λ₀,λ₁ ≥ 0, λ₀ ≠ λ₁}; reason: Online Appendix V: "Say it is diffuse if it is fully supported on this parameter space. Proposition 2 follows."; the preference level λ is a positive scale
--   - reading: "as L → +∞, all mechanisms that attain sup … imposes a hard limit at a finite level" → for all sufficiently large L, every Bayes-optimal φ on [0,L] has a level l̄ < L with φ_l = +∞ a.s. for every l > l̄ (ImposesHardLimit, as in Theorem 4 (ii)); reason: the hard-limit notion of Theorem 4 (ii) on each technology space [0,L] of the growing family
--   - reading: the jump size J of dX = θ dl + σ dB + J dN (not specified) → an arbitrary fixed real J; reason: the source leaves J unspecified; the statement holds for every J
--   - reading: the agent learns from the Lévy signal; the principal does not learn (setting of Example 1, §4) → agent filtration F_l = ⋂_{ε>0} σ(X_s : s ≤ min(l+ε, L)) (not completed), G trivial; reason: the right-continuous natural filtration of the signal; §4 assumes no principal learning
--   - encoding: agent utility λ^{1−γ} c^{1−γ}/(1−γ) and principal utility c^{1−γ_P}/(1−γ_P) → λ^{1−γ}(c^{1−γ} − 1)/(1−γ) and (c^{1−γ_P} − 1)/(1−γ_P), log c at γ = 1; reason: additive constants change no agent choice and shift every Bayesian payoff by the same constant; the normalization gives V(µ,0) = 0 and covers γ = 1, where the printed formula is undefined
--   - reading: the Bayesian integral ∫ E[V(µ_ℓ*, ℓ*(φ,F,U))] df over (U,F) → the extended-real integral E_f[X⁺] − E_f[X⁻] of the payoff as a function of the parameter, for a parameter family of signals jointly measurable in (p, ω); reason: the paper does not specify measurability; the joint construction of the processes on one space is the parametric family the prior is put on
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Proposition 2, p. 37; Online Appendix V, pp. 23–24

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_ea.hex_23.Def_RobustTechReg_crraPayoff
import Definitions.hex_c5.hex_2c.Def_RobustTechReg_IsBayesOpt

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace RobustTechReg

/-- **Proposition 2** (arXiv:2408.17398v2, Proposition 2 (Informal), p. 37, made precise in Online
Appendix V, pp. 23–24; corrected: interior prior). In the setting of Example 1 the principal has
CRRA preferences over consumption with risk aversion `γ_P > 0`, consumption is `c(1,l) = exp(a·l)`,
`c(0,l) = exp(−b·l)` (`a, b > 0`), and the principal does not learn. The agent has CRRA preference
`u(θ,l) = λ^{1−γ} c(θ,l)^{1−γ}/(1−γ)` with level `λ` and risk aversion `γ ∈ [0, γ_P]`, and learns
from the Lévy signal `dX_l = θ dl + σ dB_l + J dN_l` (`σ ≥ 0`, `N` Poisson with intensity
`λ_θ ≥ 0` in state `θ`, `λ₀ ≠ λ₁`). If the regulator's prior `f` over `⟨(λ,γ),(σ,λ₀,λ₁)⟩` is
diffuse (fully supported on this parameter space), then as `L → +∞` every mechanism attaining
`sup_{φ ∈ Φ} ∫ E[V(µ_{ℓ*}, ℓ*(φ,F,U))] df` imposes a hard limit at a finite level: for all
sufficiently large `L`, every Bayes-optimal `φ` on `[0, L]` prohibits all levels above some
`l̄ < L`.

**Formalization Note** The technology spaces are `[0, x]`; the agent's filtration for parameter
`p` is the right-continuous filtration generated by the signal `X p` (one signal process per
parameter, jointly measurable in the parameter). The prior `µ₀` is interior: for `µ₀ = 1` every
agent develops to `L` under `φ = 0`, which then attains the Bayesian optimum `V(1,L)` without a
hard limit; for `µ₀ = 0` every agent stops at `0` under `φ = 0`, again optimal without a hard
limit. -/
theorem proposition_2 {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (γP a b J : ℝ)
    (hγP : 0 < γP) (ha : 0 < a) (hb : 0 < b)
    (hprior : 0 < M.prior ∧ M.prior < 1) (hMv : M.v = crraPayoff γP a b)
    (f : Measure LevyParam) (hf : IsDiffusePrior γP f)
    (X : LevyParam → ℝ≥0 → Ω → ℝ) (hX : ∀ p ∈ levyParamSpace γP, IsLevySignal M J p (X p))
    (hXmeas : ∀ t, Measurable (fun q : LevyParam × Ω => X q.1 t q.2))
    (Ls : ℝ → TechSpace) (hLs : ∀ x, 0 < x → (Ls x).carrier = Set.Icc 0 x)
    (S : (x : ℝ) → Setting M (Ls x)) (hS : ∀ x, NoPrincipalLearning (S x))
    (F : (x : ℝ) → LevyParam → Learning (S x))
    (hF : ∀ x, ∀ p ∈ levyParamSpace γP, ∀ l, (F x p).F l = signalSigma (Ls x) (X p) l) :
    ∀ᶠ x in atTop, ∀ φ : (Ls x).Lvl → Ω → EReal,
      IsBayesOpt (S x) f (F x) (levyAgent a b) φ → ImposesHardLimit (S x) φ := by sorry

end RobustTechReg
