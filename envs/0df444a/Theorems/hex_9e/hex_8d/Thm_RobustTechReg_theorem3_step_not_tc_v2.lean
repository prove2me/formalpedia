-- Prove2me | Theorems.hex_9e.hex_8d.Thm_RobustTechReg_theorem3_step_not_tc_v2
-- name    : RobustTechReg.theorem3_step_not_tc_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:38:17.267082+00:00
-- url     : https://prove2.me/theorems/9e8d4703-605e-557b-a77e-3cc88e459008
-- title:
--   Theorem 3 (converse), inductive step: a strict drop after $h$ breaks time-consistency
-- statement:
--   **Theorem 3, converse part: the inductive step.**
--
--   Let $L$ be finite, $0<P(\theta=1)<1$, and let $\bar\ell$ be the principal's a.s. unique optimal $\mathcal G$-stopping level, with $\bar\ell\ne\bar L$ on a set of positive probability. Let $\varphi\in\Phi$ be dually robust with no infinite subsidies at $\mathcal G$-stopping levels. Let $h\le\bar\ell$ be a $\mathcal G$-stopping level such that:
--
--   1. $\varphi$ is pathwise nonincreasing after $h$ up to the limit: a.s., $\varphi_{l_2}\le\varphi_{l_1}$ whenever $h<l_1\le l_2\le\bar\ell$;
--   2. the transfer drops strictly between $h$ and $\bar\ell$ on a positive-probability event: there are $d>0$ and an event $D\in\mathcal G_{\bar L}$ with $P(D)>0$ such that on $D$
--   $$
--   h<\bar\ell,\qquad \varphi_{\bar\ell}\in\mathbb R,\qquad \varphi_h\ \ge\ \varphi_{\bar\ell}+d.
--   $$
--
--   Then the adaptive sandbox $\varphi^*$ conditionally dominates $\varphi$ at $h$ on the continuation event $\{\ell^*(\varphi)>h\}$: it is weakly better for every learning process and agent preference on every $\mathcal G_h$-event, and strictly better for some. In particular $\varphi$ is **not time-consistent**.
--
--   This is the inductive step in the proof of the converse part of Theorem 3 ("for $\varphi$ to be conditionally undominated at $l_k$, $\varphi_{l_k\wedge\bar\ell}=\varphi_{l_{k+1}\wedge\bar\ell}$ almost surely"). Applied level by level from the top, it shows that a time-consistent dually-robust mechanism has a transfer that is constant up to $\bar\ell$.
--
--   **Formalization Note** The hypotheses $L$ finite, $0<p<1$, no infinite subsidies and $P(\bar\ell\ne\bar L)>0$ match `RobustTechReg.lemma5_option_finite_v2`, which is used in the proof. The deviation that breaks time-consistency is the sandbox itself; it is an admissible deviation by `RobustTechReg.sandbox_admissible_deviation_v2`.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, proof of Theorem 3, 'All other dually-robust mechanisms are not time-consistent', base step and inductive step (pp. 71-72), using Lemma 8 (p. 63)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_step_not_tc_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (hfin : L.carrier.Finite)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top)
    (h : Ω → L.Lvl) (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω → φ l2 ω ≤ φ l1 ω)
    (D : Set Ω) (hDG : MeasurableSet[Filtration.top' S.G] D) (hDpos : M.P D ≠ 0)
    (d : ℝ) (hd : 0 < d)
    (hD : ∀ ω ∈ D, h ω < ℓbar ω ∧ φ (ℓbar ω) ω = (((φ (ℓbar ω) ω).toReal : ℝ) : EReal) ∧
      ((((φ (ℓbar ω) ω).toReal + d : ℝ)) : EReal) ≤ φ (h ω) ω) :
    CondDom S φ (sandbox ℓbar) h (contEvent S φ h) ∧ ¬ TimeConsistent_v2 S φ := by sorry
end RobustTechReg
