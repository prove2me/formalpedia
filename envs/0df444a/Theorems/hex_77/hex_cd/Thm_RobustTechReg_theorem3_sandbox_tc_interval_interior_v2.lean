-- Prove2me | Theorems.hex_77.hex_cd.Thm_RobustTechReg_theorem3_sandbox_tc_interval_interior_v2
-- name    : RobustTechReg.theorem3_sandbox_tc_interval_interior_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:44:37.576809+00:00
-- url     : https://prove2.me/theorems/77cd5b54-c585-5486-a4fd-9336c4cde166
-- title:
--   Theorem 3: the sandbox is time-consistent (interval $\mathcal L$, interior prior)
-- statement:
--   This is the first part of Theorem 3 of the source (the adaptive sandbox is time-consistent) for a continuous technology space and an interior prior.
--
--   Let the technology space be an interval $\mathcal L=[a,b]$, and let the prior $\mu_{0-}=P(\theta=1)$ satisfy $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem (OSP), and assume the principal's optimal stopping level is unique. Then the adaptive sandbox
--
--   $$
--   \varphi^*_l=\begin{cases}0,& l\le\bar\ell,\\ +\infty,& l>\bar\ell\end{cases}
--   $$
--
--   is time-consistent. That is, at no $\mathcal G$-stopping level $h$ is there a mechanism $\varphi'$ (well posed from $h$ on) that conditionally dominates the continuation of $\varphi^*$, either on the event where the sandbox agent stops at $h$ or on the event where it continues.
--
--   Together with the [degenerate-prior case](p2m:theorem/339970e2-037a-517f-93e8-97d0dfbfcd0e), this gives the [interval case](p2m:theorem/aba9cd33-96c1-5ca2-ba92-7b482ff2e00f).
--
--   **Formalization Note** $\bar\ell$ is `IsLBar`, uniqueness is `UniquePrincipalOpt`, and time consistency is `TimeConsistent_v2`.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 3 (p. 25), proof in Appendix A.6, pp. 68ff

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_sandbox_tc_interval_interior_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω}
    {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (a b : ℝ) (hab : a ≤ b) (hL : L.carrier = Set.Icc a b)
    (hp : 0 < M.prior ∧ M.prior < 1) :
    TimeConsistent_v2 S (sandbox ℓbar) := by sorry
end RobustTechReg
