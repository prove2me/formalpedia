-- Prove2me | Theorems.hex_7b.hex_1c.Thm_RobustTechReg_theorem2_undominated_finite_v2
-- name    : RobustTechReg.theorem2_undominated_finite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:53:56.426524+00:00
-- url     : https://prove2.me/theorems/7b1c2ba7-7de0-51da-a9dd-d55a76546b3f
-- title:
--   Theorem 2 (first part, finite $L$): the sandbox is undominated
-- statement:
--   First half of Theorem 2 (the adaptive sandbox is undominated), for a finite technology space, among mechanisms without infinite subsidies.
--
--   Let $L$ be finite and let both states have positive prior probability ($0<p<1$). Let $\bar\ell$ be the a.s. unique solution of the principal's direct-experimentation problem, and assume $\bar\ell$ is not almost surely the largest level $\bar L=\max L$. Then no adaptive mechanism $\varphi\in\Phi$ without infinite subsidies ($\varphi_s>-\infty$ for every stopping level $s$) dominates the adaptive sandbox $\varphi^*$. That is, there is no such $\varphi$ with
--
--   $$
--   \mathbb E\big[V(\mu_{\ell^*(\varphi^*,F,U)},\ell^*(\varphi^*,F,U))\big]\le\mathbb E\big[V(\mu_{\ell^*(\varphi,F,U)},\ell^*(\varphi,F,U))\big]\quad\text{for all }(F,U)
--   $$
--
--   and strict inequality for some $(F,U)$.
--
--   This is Step 2 of the proof of Theorem 2 (Appendix A.5, pp. 65–67). A mechanism that weakly dominates $\varphi^*$ is itself dually-robust. If its transfer at some level below $\bar\ell$ exceeded the transfer at $\bar\ell$, the agent with preference $U=\varepsilon V$ who learns the bad state at that level would continue to $\bar\ell$ to collect the subsidy, whereas under $\varphi^*$ she stops, so $\varphi^*$ does strictly better. Hence the dominating mechanism is flat up to $\bar\ell$ and has the hard limit above it, and then by Lemma 8 it cannot do strictly better than $\varphi^*$.
--
--   **Formalization Note** Dominance is `Dominates` and $\Phi$ is `InPhi_v2`. The restriction to mechanisms without infinite subsidies (`NoInfSubsidy`) and the assumption that $\bar\ell$ is not a.s. $\bar L$ (stated through the real-valued levels) are the hypotheses under which the finite-$L$ tools (Corollary 1, Lemma 5) are available.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Theorem 2 (p. 21), proof Step 2 in Appendix A.5 (pp. 65-67)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_undominated_finite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by sorry
end RobustTechReg
