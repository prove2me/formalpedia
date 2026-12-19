-- Prove2me | Theorems.hex_57.hex_15.Thm_RobustTechReg_lemma5_option_stop_infinite_v2
-- name    : RobustTechReg.lemma5_option_stop_infinite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:31:19.576021+00:00
-- url     : https://prove2.me/theorems/57153cb1-45c2-5f9a-8762-fb58d69dc12f
-- title:
--   Lemma 5 (necessity of option), continuum $\mathcal L$
-- statement:
--   This is Lemma 5 of the source (*necessity of option*) for an infinite (continuum) technology space.
--
--   Let $\mathcal L$ be infinite and $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem, assume it is the unique solution, and assume $\bar\ell$ is not almost surely the top level. Let $\varphi$ be a dually-robust mechanism without infinite subsidies. Then every $\mathcal G$-stopping level $\ell$ with $\ell\le\bar\ell$ almost surely satisfies
--   $$
--   \varphi_{\bar\ell}\le\varphi_\ell\qquad\text{almost surely}.
--   $$
--
--   So no dually-robust mechanism grants a strictly positive subsidy for continuing from an earlier stopping level up to the hard limit $\bar\ell$. The finite-$\mathcal L$ case is [lemma5_option_finite_v2](p2m:theorem/c2046bfc-d2ea-596b-a0ec-e4c51ea5897e). Through [pathwise_le_of_stopLevels](p2m:theorem/5fae9420-eb4f-5db7-a1b6-13a2cafdafe0), this statement yields the [pathwise option property](p2m:theorem/cda6e518-57f7-595a-acdc-e854f945d212).
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix, Lemma 5 (Necessity of option), p. 58, with proof pp. 58-61.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem lemma5_option_stop_infinite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top)
    (ℓ : Ω → L.Lvl) (hℓ : IsStopLevel S.G ℓ) (hle : ∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω) :
    ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓ ω) ω := by sorry
end RobustTechReg
