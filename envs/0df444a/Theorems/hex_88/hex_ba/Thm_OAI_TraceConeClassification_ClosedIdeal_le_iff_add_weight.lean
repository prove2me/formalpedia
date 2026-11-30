-- Prove2me | Theorems.hex_88.hex_ba.Thm_OAI_TraceConeClassification_ClosedIdeal_le_iff_add_weight
-- name    : OAI.TraceConeClassification.ClosedIdeal.le_iff_add_weight
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T14:44:33.203622+00:00
-- url     : https://prove2.me/theorems/88ba2628-dd34-51bd-ac3f-80c300fd058a
-- title:
--   Inclusion of closed ideals is read from sums of their weights: I ⊆ J iff τ_I + τ_J = τ_I
-- statement:
--   Let $A$ be a non-unital complex C*-algebra (with its usual order of positive elements). An *extended trace* is an additive, positively homogeneous, tracial, lower-semicontinuous map $\tau:A_+\to[0,\infty]$ with $\tau(0)=0$ (bundle `Def_TraceIdealTransportSupport`); a *closed ideal* is a norm-closed complex star-subalgebra $I\subseteq A$ with $AI\subseteq I$ and $IA\subseteq I$, ordered by inclusion (bundle `Def_TraceIdealTransportClosedIdeal`). For a closed ideal $I$, `ClosedIdeal.weight I` is an extended trace $\tau_I$ chosen from `closed_ideal_weight_exists`: it is $0$ on $I\cap A_+$ and $\infty$ on the rest of $A_+$. Sums of extended traces are pointwise. Then, for closed ideals $I,J$, $I\subseteq J$ if and only if $\tau_I+\tau_J=\tau_I$.
--
--   The paper's proof of Proposition 2.2 begins: "The additive idempotents of the trace cone are exactly the ideal weights τI . Indeed τ + τ = τ forces every value to be zero or infinity, and the zero set is a closed ideal. Moreover I ⊆ J ⇐⇒ τI + τJ = τI" (p. 9).
--
--   Source: OpenAI's openai/math, result family 301 ("Trace cones and Razak–Jacelon stabilization"), comparator challenge `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` at commit 3344da5, published here verbatim apart from the challenge's namespace, universe and variable lines repeated around it. Preprint: OpenAI, [The trace cone classifies Razak–Jacelon stabilizations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf) (September 25, 2026).
-- source:
--   OpenAI, "The trace cone classifies Razak-Jacelon stabilizations" (preprint, September 25, 2026), proof of Proposition 2.2, p. 9, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf; OpenAI Math Release, result family 301; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean, Apache License 2.0

import Definitions.hex_cf.hex_93.Def_TraceIdealTransportClosedIdeal

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ClosedIdeal
theorem le_iff_add_weight (I J : ClosedIdeal A) :
    I ≤ J ↔ I.weight.add J.weight = I.weight := by sorry

end ClosedIdeal

end TraceConeClassification
end

end OAI
