-- Prove2me | Theorems.hex_62.hex_c8.Thm_IdentityTesting39_ExactRadius_head_project
-- name    : IdentityTesting39.ExactRadius.head_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:16.54602+00:00
-- url     : https://prove2.me/theorems/62c8d5d9-7428-49d4-92d5-23e996e44e20
-- title:
--   §6.1: projected minimum-variance tail laws for an excess witness
-- statement:
--   Let $q$ be a probability vector on a finite label set $\iota$ with head label $i_0$ and tail $T=\iota\setminus\{i_0\}$, let $n>0$, and let $x$ be a feasible witness of the excess program $J_n^+(q,\varepsilon)$: scalar moment tuples $(r_i,w_i,e_i,d_i)$ of laws on $[0,1]$ for $i\in T$, with $\sum_{i\in T}e_i\ge\varepsilon$ and the head supplying the remaining mean, whose objective
--
--   $$\max\Bigl\{n\sum_{i\in\iota}T_{q_i}(r_i),\ n^2\sum_{i\in T}\Phi_{q_i}(w_i)\Bigr\}$$
--
--   is at most $j$. Then there are prepared two-point tail laws $\mathrm{TP}(\ell_i,u_i,p_i)$, $i\in T$ (deterministic, local or sparse, each with mean $m_i\ge q_i$), such that
--
--   $$\sum_{i\in T}\mathbb E(U_i-q_i)_+\ge\varepsilon,\qquad n\sum_{i\in T}T_{q_i}(m_i)\le j,\qquad n^2\sum_{i\in T}\Phi_{q_i}\bigl(\mathbb E(U_i-q_i)^2\bigr)\le j .$$
--
--   This is the first step of §6.1: each tail mean below its reference value is raised to the reference value while its expected excess is preserved, and each law is replaced by the minimum-variance law (8) with the same mean, deficit and excess; both operations decrease the triangular and collision costs.
--
--   **Formalization Note** The laws are encoded by the predicate `HeadPreparedFamily` of the definition `IdentityTesting39_ExactRadius_HeadLaws`.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §6.1 first paragraph (printed p.7: 'Choose scalar minimum-variance tail laws. For an excess witness, project every r_i < q_i upward to q_i, preserving e_i'), §5 display (8) and the monotonicity paragraph (printed p.6), Appendix C.1 (printed p.18)

import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §6.1, printed pp.7–8: projecting tail means up to the reference, with minimum-variance laws. -/
theorem head_project {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι)
    (x : MomentFamily ι) (hq : ProbabilityVector q) (hn : 0 < n)
    (hx : x ∈ feasibleMoments q ε (.excess i₀)) (hj : objective q (.excess i₀) n x ≤ j) :
    ∃ lo hi p : ι → ℝ, HeadPreparedFamily q ε n j i₀ lo hi p := by sorry

end IdentityTesting39.ExactRadius
