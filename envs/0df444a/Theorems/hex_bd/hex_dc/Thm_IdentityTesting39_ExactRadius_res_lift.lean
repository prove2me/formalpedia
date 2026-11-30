-- Prove2me | Theorems.hex_bd.hex_dc.Thm_IdentityTesting39_ExactRadius_res_lift
-- name    : IdentityTesting39.ExactRadius.res_lift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:31:19.404455+00:00
-- url     : https://prove2.me/theorems/bddc70c9-68eb-52be-825b-2569a56563aa
-- title:
--   The reference-proportional lift preserves total variation and Poisson-mixture closeness
-- statement:
--   Let $q$ be a probability vector on a finite label set $\iota$, let $R\subseteq\iota$ with $Q_0=q(R)>0$, let $Q$ be the collapsed reference (head label of mass $Q_0$, all labels outside $R$ unchanged), and let $n\ge0$. For a vector $P$ on the collapsed labels define its lift $p$ by
--
--   $$p_i=\frac{P_0\,q_i}{Q_0}\ (i\in R),\qquad p_i=P_i\ (i\notin R).$$
--
--   Then:
--
--   1. the lift is a measurable map;
--   2. if $P$ is a probability vector, so is its lift, and $\operatorname{TV}(p,q)=\operatorname{TV}(P,Q)$;
--   3. if $\pi$ is a prior on collapsed probability vectors, its image $\pi'$ under the lift is a prior on probability vectors of $\iota$, and the Poisson-$n$ mixtures satisfy
--
--   $$\operatorname{TV}\bigl(\mathbb E_{p\sim\pi'}\textstyle\bigotimes_i\mathrm{Poi}(np_i),\ \bigotimes_i\mathrm{Poi}(nq_i)\bigr)\le \operatorname{TV}\bigl(\mathbb E_{P\sim\pi}\textstyle\bigotimes_a\mathrm{Poi}(nP_a),\ \bigotimes_a\mathrm{Poi}(nQ_a)\bigr).$$
--
--   The last item holds because refining the head count according to $q_i/Q_0$ is a fixed Markov kernel mapping both experiments to their lifts (Poisson splitting), and total variation cannot increase under a Markov kernel.
--
--   **Formalization Note** Total variation of measures is `MarkovChainCLT.tvDist`, the supremum of $|\mu(A)-\nu(A)|$ over measurable sets.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §7 last paragraph (printed p.11, PDF p.12): lift of collapsed laws and refinement of head observations

import Definitions.hex_7c.hex_7c.Def_IdentityTesting39_ExactRadius_Reservoir

open MeasureTheory
open scoped BigOperators

namespace IdentityTesting39.ExactRadius

/-- §7, last paragraph, printed p.11 / PDF p.12: the reference-proportional lift. -/
theorem res_lift {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (R : Finset ι) (n : ℝ)
    (hq : ProbabilityVector q) (hR : 0 < ∑ i ∈ R, q i) (hn : 0 ≤ n) :
    Measurable (liftVector q R) ∧
      (∀ P : CollapsedLabels R → ℝ, ProbabilityVector P →
        ProbabilityVector (liftVector q R P) ∧
        FoundationsRL.GeneralDM.totalVariationDiscrete (liftVector q R P) q =
          FoundationsRL.GeneralDM.totalVariationDiscrete P (collapsedReference q R)) ∧
      (∀ π : Measure (CollapsedLabels R → ℝ), NormalizedPrior π →
        NormalizedPrior (liftPrior q R π) ∧
        MarkovChainCLT.tvDist (poissonMixture n (liftPrior q R π)) (poissonExperiment n q) ≤
          MarkovChainCLT.tvDist (poissonMixture n π) (poissonExperiment n (collapsedReference q R))) := by sorry

end IdentityTesting39.ExactRadius
