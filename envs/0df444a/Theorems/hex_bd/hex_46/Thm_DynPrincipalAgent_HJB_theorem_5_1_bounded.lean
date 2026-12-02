-- Prove2me | Theorems.hex_bd.hex_46.Thm_DynPrincipalAgent_HJB_theorem_5_1_bounded
-- name    : DynPrincipalAgent.HJB.theorem_5_1_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:38:41.60916+00:00
-- url     : https://prove2.me/theorems/bd46f622-ebbe-5dc9-99f6-6ed32a217512
-- title:
--   Theorem 5.1 (i): $\bar u_n$ is bounded on $[0,T]$
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7). Assume moreover that, for every type $\theta$, the zero-sensitivity effort $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$; on $[0,T]$ it vanishes identically. Then for every $n\ge0$ the new-hire value (3.7), (5.1),
--   $$\bar u_0(t)=\sup_{\theta\in\Theta}V^P_0(\theta;t)-c^P_t,\qquad \bar u_{n}(t)=\sup_{\theta\in\Theta}u_{n}(\theta;t,R^\theta_t)-c^P_t\quad(n\ge1),$$
--   is bounded on $[0,T]$: there is $K_n$ with $|\bar u_n(t)|\le K_n$ for all $t\in[0,T]$.
--
--   This is the boundedness part of Theorem 5.1 (i) (and of Lemma 3.6 for $n=0$). The upper bound comes from the a priori estimate (2.20). For the lower bound, the principal may always hire some type $\theta$ at its reservation $R^\theta_t$ with the deterministic contract of Lemma 3.4, under which the agent never quits. This yields $u_n(\theta;t,R^\theta_t)\ge-C_0(T-t)$.
--
--   **Formalization Note** $\bar u_n$ is `Model.ubarN`. The supremum over types is `iSup`; for an empty type space it is $0$, and then $\bar u_n=-c^P$ is bounded by Assumption 3.1(iii). The measurability hypothesis makes the zero-sensitivity contracts admissible: their effort must be progressively measurable on the whole time axis, including $s>T$, where `Model.Ih` is unconstrained.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 5.1 (i), p. 28 ("un is bounded and uniformly continuous on [0, T] with certain modulus of continuity function ρn, and un(T) = −c^P_T"); Lemma 3.6, p. 15 (n = 0); lower bound as in the proof of Proposition 4.4, p. 27.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_5_1_bounded {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : ∀ θ : Θ, Measurable fun s : ℝ => M.Ih θ s 0) (n : ℕ) :
    ∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) M.T, |M.ubarN S n t| ≤ K := by sorry
end DynPrincipalAgent.HJB
