-- Prove2me | Theorems.hex_b7.hex_6e.Thm_RobustTechReg_theorem2_infinite_v2
-- name    : RobustTechReg.theorem2_infinite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:31:24.228573+00:00
-- url     : https://prove2.me/theorems/b76e3632-fd29-576c-8de0-5bbdc5dcc9bc
-- title:
--   Theorem 2 for a continuous technology space
-- statement:
--   Let the technology space $L$ be infinite, i.e. a non-degenerate closed interval $[a,b]$. Let $\bar\ell$ be the principal's (largest, a.s. unique) optimal direct-experimentation stopping level and $\varphi^*$ the adaptive sandbox it induces. Then both claims of Theorem 2 hold:
--
--   1. $\varphi^*$ is undominated;
--   2. if $0<\mu_{0-}<1$ and $\bar\ell<L$ a.s., every dually-robust regular mechanism without infinite subsidies that is not equivalent to $\varphi^*$ is dominated by $\varphi^*$.
--
--   This is the continuous-$L$ half of `theorem_2_v2`; the finite half is reduced to the finite-$L$ results.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Section 3.2, Theorem 2 (p. 21), and Appendix A.5 (Proof of Theorem 2), continuous technology space.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_infinite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hinf : ¬ L.carrier.Finite) :
    Undominated_v2 S (sandbox ℓbar) ∧
      (0 < M.prior → M.prior < 1 → (∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) < L.top) →
        ∀ φ, SolvesD_v2 S φ → NoInfSubsidy S φ → IsRegular S φ →
          ¬ EquivMech S φ (sandbox ℓbar) → Dominates S (sandbox ℓbar) φ) := by sorry
end RobustTechReg
