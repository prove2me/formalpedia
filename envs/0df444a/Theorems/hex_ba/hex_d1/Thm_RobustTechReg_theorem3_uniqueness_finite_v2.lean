-- Prove2me | Theorems.hex_ba.hex_d1.Thm_RobustTechReg_theorem3_uniqueness_finite_v2
-- name    : RobustTechReg.theorem3_uniqueness_finite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:07:50.408924+00:00
-- url     : https://prove2.me/theorems/bad15573-b4d6-52e8-8700-51bbb60d72dd
-- title:
--   Theorem 3 (uniqueness, finite $L$): time-consistent dually-robust $\Rightarrow$ sandbox
-- statement:
--   Uniqueness half of Theorem 3 (time-consistency) for a finite technology space.
--
--   Let $L$ be finite with at least two levels ($\min L<\max L$), let both states have positive prior probability ($0<p<1$), and let $\bar\ell$ be the a.s. unique solution of the principal's direct-experimentation problem. Then every dually-robust mechanism $\varphi$ that gives no infinite subsidy ($\varphi_s>-\infty$) and is time-consistent is equivalent to the adaptive sandbox $\varphi^*$. That is, for a $\mathcal G_{\min L}$-measurable random variable $\alpha$,
--
--   $$
--   \varphi_s=\varphi^*_s+\alpha\qquad\text{a.s., for every stopping level } s .
--   $$
--
--   This is exactly the second claim of Theorem 3 (p. 25) in the form of the mission goal. The proof (Appendix A.6, p. 72) is a backward induction over the finitely many levels.
--
--   1. *Finite transfer at $\bar\ell$.* By [the finite-transfer case](p2m:theorem/b39cc2ed-0fe8-51fb-bc2c-e7b28650e868), any strict drop of $\varphi$ below $\bar\ell$ makes the sandbox continuation conditionally dominate $\varphi$.
--   2. *Remaining case: $\varphi_{\bar\ell}=+\infty$ with positive probability.* This forces $\bar\ell=\max L$ a.s., and dual robustness then forces $\varphi\equiv+\infty$ on a positive-probability event. The agent is then pushed to $\max L$ under every learning process, and the sandbox conditionally dominates $\varphi$ at $\min L$, so $\varphi$ is not time-consistent.
--
--   **Formalization Note** Time-consistency is `TimeConsistent_v2`, dual robustness `SolvesD_v2`, and equivalence `EquivMech`.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Theorem 3 (p. 25), proof in Appendix A.6 (pp. 68-72)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_uniqueness_finite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S) :
    L.carrier.Finite → 0 < M.prior → M.prior < 1 → ((L.bot : L.Lvl) : ℝ) < L.top →
      ∀ φ, SolvesD_v2 S φ → NoInfSubsidy S φ → TimeConsistent_v2 S φ →
        EquivMech S φ (sandbox ℓbar) := by sorry
end RobustTechReg
