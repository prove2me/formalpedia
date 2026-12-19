-- Prove2me | Theorems.hex_b3.hex_9c.Thm_RobustTechReg_theorem3_uniqueness_finbar_v2
-- name    : RobustTechReg.theorem3_uniqueness_finbar_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:02:07.254254+00:00
-- url     : https://prove2.me/theorems/b39cc2ed-0fe8-51fb-bc2c-e7b28650e868
-- title:
--   Theorem 3 (uniqueness, finite $L$, $\varphi_{\bar\ell}<\infty$): time-consistent $\Rightarrow$ sandbox
-- statement:
--   Uniqueness half of Theorem 3 for a finite technology space, for mechanisms with a finite transfer at the direct-experimentation level.
--
--   Let $L$ be finite, let both states have positive prior probability ($0<p<1$), and let $\bar\ell$ be the a.s. unique solution of the principal's direct-experimentation problem. Let $\varphi$ be a mechanism such that:
--
--   1. $\varphi$ is dually-robust;
--   2. $\varphi$ gives no infinite subsidy ($\varphi_s>-\infty$);
--   3. $\varphi$ is time-consistent;
--   4. $\varphi$ charges a finite transfer at $\bar\ell$, i.e. $\varphi_{\bar\ell}<+\infty$ a.s.
--
--   Then $\varphi$ is equivalent to the adaptive sandbox: for a $\mathcal G_{\min L}$-measurable random variable $\alpha$,
--
--   $$
--   \varphi_s=\varphi^*_s+\alpha\qquad\text{a.s., for every stopping level } s.
--   $$
--
--   This strengthens [the non-degenerate version](p2m:theorem/57f519ec-7def-51d9-b5e4-414fa769ad54). When $\bar\ell$ is not a.s. the largest level, a dually-robust mechanism automatically has $\varphi_{\bar\ell}<\infty$ a.s. The present statement also covers the degenerate case $\bar\ell=\max L$ a.s., provided the transfer at the top level is finite. The remaining case for Theorem 3, $\bar\ell=\max L$ a.s. with $\mathbb P(\varphi_{\max L}=+\infty)>0$, is not covered.
--
--   **Formalization Note** Equivalence is `EquivMech`, time-consistency is `TimeConsistent_v2`, and dual robustness is `SolvesD_v2`.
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
theorem theorem3_uniqueness_finbar_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (hfin : L.carrier.Finite)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hfb : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤)
    (hTC : TimeConsistent_v2 S φ) :
    EquivMech S φ (sandbox ℓbar) := by sorry
end RobustTechReg
