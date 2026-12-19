-- Prove2me | Theorems.hex_5f.hex_64.Thm_RobustTechReg_theorem2_undominated_degenerate_v2
-- name    : RobustTechReg.theorem2_undominated_degenerate_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:31:29.81659+00:00
-- url     : https://prove2.me/theorems/5f6435b8-63d1-594e-b2ef-75c03a53630f
-- title:
--   Theorem 2 (undominatedness) under a degenerate prior $\mu_{0-}\in\{0,1\}$
-- statement:
--   Let $\bar\ell$ be the principal's (largest, a.s. unique) optimal direct-experimentation stopping level and $\varphi^*$ the adaptive sandbox it induces. If the common prior is degenerate,
--
--   $$
--   \mu_{0-}\in\{0,1\},
--   $$
--
--   then $\varphi^*$ is undominated: no adaptive mechanism $\varphi'\in\Phi$ yields a weakly higher principal payoff $E[V(\mu_{\ell^*},\ell^*)]$ for every learning process and agent preference $(F,U)$, and a strictly higher payoff for some.
--
--   With a known state the sandbox agent always stops at the level maximizing $v(\theta,\cdot)$ below $\bar\ell$: $L$ in the good state and $\min L$ in the bad state. This is pathwise optimal for the principal. The degenerate priors are the cases excluded by the hypothesis $0<\mu_{0-}<1$ of the finite-$L$ undominatedness results.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Section 3.2, Theorem 2 (p. 21), and Appendix A.5 (Proof of Theorem 2), degenerate-prior case of "phi* is undominated".

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_undominated_degenerate_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hdeg : M.prior = 0 ∨ M.prior = 1) :
    Undominated_v2 S (sandbox ℓbar) := by sorry
end RobustTechReg
