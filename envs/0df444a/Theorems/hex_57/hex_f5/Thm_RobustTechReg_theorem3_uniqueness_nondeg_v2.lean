-- Prove2me | Theorems.hex_57.hex_f5.Thm_RobustTechReg_theorem3_uniqueness_nondeg_v2
-- name    : RobustTechReg.theorem3_uniqueness_nondeg_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:44:05.583476+00:00
-- url     : https://prove2.me/theorems/57f519ec-7def-51d9-b5e4-414fa769ad54
-- title:
--   Theorem 3 (uniqueness, finite $L$, $\bar\ell\ne\bar L$): time-consistent $\Rightarrow$ sandbox
-- statement:
--   Uniqueness half of Theorem 3 for a finite technology space, in the case where the direct-experimentation solution $\bar\ell$ is not almost surely the largest level.
--
--   Let $L$ be finite, let both states have positive prior probability ($0<p<1$), let $\bar\ell$ be the a.s. unique solution of the principal's direct-experimentation problem, and suppose that $\mathbb P(\bar\ell<\bar L)>0$, where $\bar L=\max L$. Let $\varphi$ be a dually-robust mechanism without infinite subsidies ($\varphi_s>-\infty$ for every stopping level $s$) that is time-consistent. Then $\varphi$ is equivalent to the adaptive sandbox $\varphi^*$, i.e. there is a $\mathcal G_{\min L}$-measurable random variable $\alpha$ with
--
--   $$
--   \varphi_s=\varphi^*_s+\alpha\qquad\text{a.s., for every stopping level } s,
--   $$
--
--   where $\varphi^*_\ell=0$ for $\ell\le\bar\ell$ and $\varphi^*_\ell=+\infty$ for $\ell>\bar\ell$.
--
--   This is the conclusion of the proof of Theorem 3 (p. 72): backward induction over the finite level set shows that a time-consistent dually-robust mechanism cannot charge a strictly larger fee at a level below $\bar\ell$ than at $\bar\ell$ (otherwise the sandbox continuation conditionally dominates it), and the hard limit above $\bar\ell$ (Corollary 1) gives $\varphi=+\infty$ beyond $\bar\ell$.
--
--   **Formalization Note** The non-degeneracy hypothesis $\neg(\bar\ell=\bar L\text{ a.s.})$ is the case covered here; the remaining case $\bar\ell=\bar L$ a.s. is treated separately. Equivalence is `EquivMech`, with $\alpha=\varphi_{\min L}$ (real part).
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Theorem 3 (p. 25), proof in Appendix (pp. 70-72)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_uniqueness_nondeg_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (hfin : L.carrier.Finite)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hTC : TimeConsistent_v2 S φ) :
    EquivMech S φ (sandbox ℓbar) := by sorry
end RobustTechReg
