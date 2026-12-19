-- Prove2me | Theorems.hex_c2.hex_04.Thm_RobustTechReg_lemma5_option_finite_v2
-- name    : RobustTechReg.lemma5_option_finite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:06:57.232438+00:00
-- url     : https://prove2.me/theorems/c2046bfc-d2ea-596b-a0ec-e4c51ea5897e
-- title:
--   Lemma 5 (necessity of option), finite $L$
-- statement:
--   **Necessity of the option (Lemma 5), finite technology space.**
--
--   Let $L$ be a finite technology space with top level $\bar L=\max L$, let the prior satisfy $0<P(\theta=1)<1$, and let $\bar\ell$ be the principal's (almost surely unique) optimal $\mathcal G$-stopping level under direct experimentation. Let $\varphi=(\varphi_l)_{l\in L}$ be a dually-robust mechanism in $\Phi$ (`SolvesD_v2`) that never charges an infinite subsidy at a $\mathcal G$-stopping level, i.e. $\varphi_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$. Assume that $\bar\ell$ is not almost surely equal to $\bar L$.
--
--   Then for every $\mathcal G$-stopping level $\ell$ with $\ell\le\bar\ell$ almost surely,
--
--   $$
--   \varphi_{\bar\ell}\;\le\;\varphi_{\ell}\qquad\text{almost surely.}
--   $$
--
--   In words: a dually-robust mechanism never subsidises the agent for stopping strictly before the hard limit $\bar\ell$; the transfer before $\bar\ell$ is weakly higher than the transfer at $\bar\ell$. Together with the hard limit (Corollary 1) this is the necessity half of Proposition 1 (limit-with-option structure of $\Phi^*$), and it is the input for the backward-induction uniqueness argument of Theorem 3.
--
--   **Formalization Note** The statement is restricted to finite $L$, to $0<p<1$, and to mechanisms with no infinite subsidy at $\mathcal G$-stopping levels (`NoInfSubsidy`), matching the companion result `RobustTechReg.corollary1_finite_v2`. The extra hypothesis "$\bar\ell\neq\bar L$ with positive probability" is needed: if $\bar\ell=\bar L$ a.s., a mechanism with $\varphi_{\bar L}\equiv+\infty$ and $\varphi_0=+\infty$ on a positive-probability $\mathcal G_0$-event makes every agent objective $-\infty$, so it is still dually robust but violates the option inequality. Under the hypothesis, $\varphi_{\bar\ell}$ is a.s. finite, which is what the paper's proof uses implicitly.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, p. 58, Lemma 5 (Necessity of option) and its proof (Steps 1-4)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem lemma5_option_finite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top)
    (ℓ : Ω → L.Lvl) (hℓ : IsStopLevel S.G ℓ) (hle : ∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω) :
    ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓ ω) ω := by sorry
end RobustTechReg
