-- Prove2me | Theorems.hex_56.hex_2f.Thm_RobustTechReg_proposition1_necessity_finite_v2
-- name    : RobustTechReg.proposition1_necessity_finite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:47.025945+00:00
-- url     : https://prove2.me/theorems/562f9744-de33-5a13-bb23-4be94df1017f
-- title:
--   Proposition 1 (necessity: limit with option), finite $L$
-- statement:
--   **Proposition 1, necessity direction (finite technology space).**
--
--   Let $L$ be finite with top level $\bar L$, suppose both states have positive prior probability, $0<P(\theta=1)<1$, and let $\bar\ell$ be the principal's a.s. unique optimal $\mathcal G$-stopping level under direct experimentation. Let $\varphi\in\Phi$ be dually robust and give no infinite subsidy at $\mathcal G$-stopping levels ($\varphi_s>-\infty$ a.s.). If $\bar\ell\neq\bar L$ with positive probability, then $\varphi$ is a *limit with option* mechanism induced by $\bar\ell$:
--
--   1. **(Limit)** for every $\mathcal G$-stopping level $s$, $\varphi_s=+\infty$ almost surely on $\{s>\bar\ell\}$;
--   2. **(Option)** for every $\mathcal G$-stopping level $s$ with $s\le\bar\ell$ a.s.,
--   $$
--   \varphi_{\bar\ell}\le\varphi_s\qquad\text{almost surely.}
--   $$
--
--   This is the forward ("only if") half of Proposition 1 of the source: dual robustness forces a hard limit at $\bar\ell$ and forbids subsidising the agent for stopping before $\bar\ell$. It combines the hard limit (Lemma 4 / Corollary 1) with the necessity of the option (Lemma 5).
--
--   **Formalization Note** The statement is restricted to finite $L$, $0<p<1$ and mechanisms without infinite subsidies, as in `RobustTechReg.corollary1_finite_v2` and `RobustTechReg.lemma5_option_finite_v2`. The hypothesis $P(\bar\ell\ne\bar L)>0$ is needed for the option part (see the formalization note of `RobustTechReg.lemma5_option_finite_v2`).
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, p. 21 Proposition 1 (forward direction), proved on pp. 56-60 via Lemma 4, Corollary 1 and Lemma 5 ('Lemma 4 and Lemma 5 imply the forward direction of Proposition 1')

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem proposition1_necessity_finite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω}
    {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hfin : L.carrier.Finite) (hp0 : 0 < M.prior)
    (hp1 : M.prior < 1) (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top) :
    IsLimitWithOption S φ ℓbar := by sorry
end RobustTechReg
