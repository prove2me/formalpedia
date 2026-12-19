-- Prove2me | Theorems.hex_cd.hex_a6.Thm_RobustTechReg_lemma5_option_pathwise_infinite_v2
-- name    : RobustTechReg.lemma5_option_pathwise_infinite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:56:25.7415+00:00
-- url     : https://prove2.me/theorems/cda6e518-57f7-595a-acdc-e854f945d212
-- title:
--   Lemma 5 (necessity of option), pathwise, infinite $\mathcal L$
-- statement:
--   This is Lemma 5 of the source (necessity of the option), in pathwise form, for an infinite (continuous) technology space.
--
--   Let $\mathcal L$ be infinite, and let $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem, assume the principal's optimal stopping level is unique, and assume $\bar\ell$ is not almost surely the top level. For every dually-robust mechanism $\varphi$ without infinite subsidies,
--
--   $$
--   P\big(\varphi_{\bar\ell}\le\varphi_l\ \text{for every } l\le\bar\ell\big)=1 .
--   $$
--
--   Together with the [finite case](p2m:theorem/c2046bfc-d2ea-596b-a0ec-e4c51ea5897e), this gives the [pathwise option for every technology space](p2m:theorem/8dcebe22-3d19-5460-8afd-daf4d433d8ba).
--
--   **Formalization Note** Paths of $\varphi$ are only lower semicontinuous. A path may dip at an isolated random level that is not a $\mathcal G$-stopping level, so the pathwise form does not follow from the inequality at countably many levels.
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
theorem lemma5_option_pathwise_infinite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by sorry
end RobustTechReg
