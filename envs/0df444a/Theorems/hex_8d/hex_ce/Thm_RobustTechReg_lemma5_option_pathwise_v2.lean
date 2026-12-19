-- Prove2me | Theorems.hex_8d.hex_ce.Thm_RobustTechReg_lemma5_option_pathwise_v2
-- name    : RobustTechReg.lemma5_option_pathwise_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:51:30.477383+00:00
-- url     : https://prove2.me/theorems/8dcebe22-3d19-5460-8afd-daf4d433d8ba
-- title:
--   Lemma 5 (necessity of option), pathwise, general $\mathcal L$
-- statement:
--   This is Lemma 5 of the source (necessity of the option) in pathwise form, for an arbitrary technology space.
--
--   Let the prior satisfy $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem, assume the principal's optimal stopping level is unique, and assume $\bar\ell$ is not almost surely the top level $L$. Let $\varphi$ be a dually-robust mechanism without infinite subsidies. Then, almost surely, the transfer at the hard limit is no larger than at any earlier level:
--
--   $$
--   P\big(\varphi_{\bar\ell}\le\varphi_l\ \text{for every } l\in\mathcal L \text{ with } l\le\bar\ell\big)=1 .
--   $$
--
--   The source states the inequality $\varphi_\ell\ge\varphi_{\bar\ell}$ a.s. for every $\mathcal G$-stopping level $\ell\le\bar\ell$. For a finite technology space the two forms are equivalent, and that case is [proved](p2m:theorem/c2046bfc-d2ea-596b-a0ec-e4c51ea5897e). Together with the limit (Corollary 1), the pathwise form gives the "limit with option" structure that Lemma 8 turns into dominance in Theorem 2.
--
--   **Formalization Note** Dual robustness is `SolvesD_v2`, the absence of infinite subsidies is `NoInfSubsidy`, $\bar\ell$ is `IsLBar`, and uniqueness is `UniquePrincipalOpt`.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.4, p. 58, Lemma 5

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem lemma5_option_pathwise_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by sorry
end RobustTechReg
