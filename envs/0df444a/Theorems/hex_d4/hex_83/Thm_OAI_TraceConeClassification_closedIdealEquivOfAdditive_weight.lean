-- Prove2me | Theorems.hex_d4.hex_83.Thm_OAI_TraceConeClassification_closedIdealEquivOfAdditive_weight
-- name    : OAI.TraceConeClassification.closedIdealEquivOfAdditive_weight
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T14:53:52.572565+00:00
-- url     : https://prove2.me/theorems/d483006a-7795-518e-b3a6-6ac45dd03aee
-- title:
--   The ideal bijection induced by an additive bijection of trace cones sends the weight of I to the weight of the image ideal
-- statement:
--   Let $A$ and $B$ be non-unital complex C*-algebras with their usual order of positive elements, and let $e$ be a bijection from the extended traces of $A$ (additive, positively homogeneous, tracial, lower-semicontinuous maps $A_+\to[0,\infty]$ vanishing at $0$; bundle `Def_TraceIdealTransportSupport`) to those of $B$ with $e(\tau+\sigma)=e(\tau)+e(\sigma)$. Let $\Phi$ be the induced bijection from closed two-sided ideals of $A$ to those of $B$ (`closedIdealEquivOfAdditive`, bundle `Def_TraceIdealTransportIdealEquiv`). Then, for every closed ideal $I$ of $A$,
--   $$\tau_{\Phi(I)}=e(\tau_I),$$
--   where $\tau_I$ is the weight of $I$ ($0$ on $I\cap A_+$, $\infty$ elsewhere).
--
--   The paper's proof of Proposition 2.2 begins: "The additive idempotents of the trace cone are exactly the ideal weights τI . Indeed τ + τ = τ forces every value to be zero or infinity, and the zero set is a closed ideal. Moreover I ⊆ J ⇐⇒ τI + τJ = τI . Thus F determines an order isomorphism of ideal lattices." (p. 9).
--
--   Source: OpenAI's openai/math, result family 301 ("Trace cones and Razak–Jacelon stabilization"), comparator challenge `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` at commit 3344da5, published here verbatim apart from `lemma` written `theorem` and the challenge's namespace, universe and variable lines repeated around it. Preprint: OpenAI, [The trace cone classifies Razak–Jacelon stabilizations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf) (September 25, 2026).
-- source:
--   OpenAI, "The trace cone classifies Razak-Jacelon stabilizations" (preprint, September 25, 2026), proof of Proposition 2.2, p. 9, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf; OpenAI Math Release, result family 301; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean, Apache License 2.0

import Definitions.hex_f1.hex_bb.Def_TraceIdealTransportIdealEquiv

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem closedIdealEquivOfAdditive_weight (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) (I : ClosedIdeal A) :
    (closedIdealEquivOfAdditive e he I).weight = e I.weight := by sorry

end TraceConeClassification
end

end OAI
