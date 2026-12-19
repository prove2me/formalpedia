-- Prove2me | Theorems.hex_52.hex_b1.Thm_RobustTechReg_theorem2_infinite_interior_v2
-- name    : RobustTechReg.theorem2_infinite_interior_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:44:38.130479+00:00
-- url     : https://prove2.me/theorems/52b18198-e878-5ba7-9dfb-97cbd6b40bde
-- title:
--   Theorem 2 for infinite $\mathcal L$, interior prior
-- statement:
--   This is Theorem 2 of the source for an infinite (continuous) technology space and an interior prior.
--
--   Let the technology space $\mathcal L$ be infinite, and let the prior satisfy $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem, and assume the principal's optimal stopping level is unique. Then:
--
--   1. the adaptive sandbox $\varphi^*$ ($\varphi^*_l=0$ for $l\le\bar\ell$, $+\infty$ above) is undominated;
--   2. if moreover $\bar\ell<L$ almost surely, then $\varphi^*$ dominates every dually-robust mechanism $\varphi$ without infinite subsidies that is regular and not equivalent to $\varphi^*$.
--
--   Together with the [degenerate-prior case](p2m:theorem/5f6435b8-63d1-594e-b2ef-75c03a53630f) (part 2 assumes an interior prior), this gives the [infinite case of Theorem 2](p2m:theorem/b76e3632-fd29-576c-8de0-5bbdc5dcc9bc).
--
--   **Formalization Note** Dual robustness is `SolvesD_v2`, undominatedness is `Undominated_v2`, and dominance is `Dominates`.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 2 (p. 21), proof in Appendix A.5, pp. 63ff

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_infinite_interior_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hinf : ¬ L.carrier.Finite) (hp : 0 < M.prior ∧ M.prior < 1) :
    Undominated_v2 S (sandbox ℓbar) ∧
      ((∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) < L.top) →
        ∀ φ, SolvesD_v2 S φ → NoInfSubsidy S φ → IsRegular S φ →
          ¬ EquivMech S φ (sandbox ℓbar) → Dominates S (sandbox ℓbar) φ) := by sorry
end RobustTechReg
