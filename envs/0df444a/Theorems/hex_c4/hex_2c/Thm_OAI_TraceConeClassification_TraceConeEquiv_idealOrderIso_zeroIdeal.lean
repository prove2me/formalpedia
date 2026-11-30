-- Prove2me | Theorems.hex_c4.hex_2c.Thm_OAI_TraceConeClassification_TraceConeEquiv_idealOrderIso_zeroIdeal
-- name    : OAI.TraceConeClassification.TraceConeEquiv.idealOrderIso_zeroIdeal
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T15:03:31.150296+00:00
-- url     : https://prove2.me/theorems/c42ce065-ee7d-55ba-9a05-11cc51a1d557
-- title:
--   Proposition 2.2 (zero ideals): an equivalence of trace cones sends the zero ideal of τ to the zero ideal of Fτ
-- statement:
--   Let $A$ and $B$ be non-unital complex C*-algebras with their usual order of positive elements. An *equivalence of trace cones* from $A$ to $B$ (`TraceConeEquiv`) is a bijection $F$ from the extended traces of $A$ to those of $B$ that preserves pointwise sums, the zero trace and multiplication by every real $r>0$, and such that $F$ and $F^{-1}$ preserve canonical convergence along every filter on the traces. The induced order isomorphism $\Phi_F$ of closed two-sided ideals (`TraceConeEquiv.idealOrderIso`) is the one with $\tau_{\Phi_F(I)}=F(\tau_I)$ for the ideal weights $\tau_I$. The zero ideal $\mathrm{Ker}(\tau)$ of an extended trace $\tau$ (`zeroIdeal`) is the finite ideal of the trace that is $0$ where $\tau$ vanishes and $\infty$ elsewhere, that is, the norm closure of $\{x:\tau(x^*x)=0\}$. Then for every extended trace $\tau$ on $A$,
--   $$\Phi_F(\mathrm{Ker}(\tau))=\mathrm{Ker}(F\tau).$$
--
--   The paper's Proposition 2.2 (Transport of ideals, p. 9): "The maps F, G identify the complete ideal lattices of P and Q, and these identifications agree. They identify the finite and zero ideals of corresponding weights."
--
--   *Formalization note.* The paper applies Proposition 2.2 to the isomorphism $F$ of trace cones coming from the invariant of $P$ and $Q$; here, as in the challenge, $F$ is any equivalence of trace cones between arbitrary non-unital C*-algebras (the compatibility with a Cuntz-semigroup map $G$ is not part of this statement).
--
--   Source: OpenAI's openai/math, result family 301 ("Trace cones and Razak–Jacelon stabilization"), comparator challenge `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` at commit 3344da5, published here verbatim apart from the challenge's namespace, universe and variable lines repeated around it. Preprint: OpenAI, [The trace cone classifies Razak–Jacelon stabilizations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf) (September 25, 2026).
-- source:
--   OpenAI, "The trace cone classifies Razak-Jacelon stabilizations" (preprint, September 25, 2026), Proposition 2.2, p. 9, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf; OpenAI Math Release, result family 301; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean, Apache License 2.0

import Definitions.hex_a8.hex_42.Def_TraceIdealTransportIdealOrderIso

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

namespace TraceConeEquiv
variable (F : TraceConeEquiv A B)
theorem idealOrderIso_zeroIdeal (τ : ExtendedTrace A) :
    F.idealOrderIso τ.zeroIdeal = (F.toEquiv τ).zeroIdeal := by
  sorry

end TraceConeEquiv

end TraceConeClassification
end

end OAI
