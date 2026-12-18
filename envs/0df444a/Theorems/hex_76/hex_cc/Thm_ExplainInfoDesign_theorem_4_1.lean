-- Prove2me | Theorems.hex_76.hex_cc.Thm_ExplainInfoDesign_theorem_4_1
-- name    : ExplainInfoDesign.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:14.551265+00:00
-- url     : https://prove2.me/theorems/76ccd07c-e7fc-525f-af6d-cee7f5760fca
-- title:
--   Theorem 4.1 — the price of explainability of K-convex-partitional policies is 1/(m+1) for every K ≥ m+1
-- statement:
--   **Theorem 4.1.** Assume continuous prior $F$ and arbitrary utility function $u$. For any $K\ge m+1$, the price of explainability of $K$-convex-partitional information policies is
--   $$\mathrm{PoE}^{\mathrm{convex}}(\mathcal C_{\mathrm{all}},K):=\inf_{\mathcal I\in\mathcal C_{\mathrm{all}}}\frac{\mathrm{OPT}^{\mathrm{convex}}_{\mathcal I}(K)}{\mathrm{OPT}_{\mathcal I}(K)}=\frac1{m+1}.$$
--
--   Here $\mathcal C_{\mathrm{all}}$ is the class of instances with a continuous prior on $[0,1]^m$ ($m\ge1$) and an upper semicontinuous interim utility with values in $[0,1]$. Formally: (lower bound) $\mathrm{OPT}_{\mathcal I}(K)\le(m+1)\,\mathrm{OPT}^{\mathrm{convex}}_{\mathcal I}(K)$ for every instance of the class; (upper bound) for every $\varepsilon>0$ some instance of the class has $\mathrm{OPT}_{\mathcal I}(K)>0$ and $\mathrm{OPT}^{\mathrm{convex}}_{\mathcal I}(K)\le\big(\frac1{m+1}+\varepsilon\big)\mathrm{OPT}_{\mathcal I}(K)$. The paper proves the upper bound with the discrete instance of Section 4.1.2 and remarks that a similar instance with a continuous prior exists; the theorem is stated, as printed, for continuous priors.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: PoE as the ratio OPT^·_I(K)/OPT_I(K) and its infimum over the class → a multiplicative bound for every instance of the class plus matching instances with OPT_I(K) > 0; reason: OPT_I(K) can be 0 (u = 0 at every attainable posterior mean); no division by zero
--   - reading: continuous prior F on [0,1]^m → IsContinuousPrior (cube m): a probability measure on [0,1]^m, absolutely continuous w.r.t. Lebesgue measure, with full support on [0,1]^m; reason: Section 2 defines the prior as absolutely continuous with full support on [0,1]; Section 4 carries it to [0,1]^m
--   - reading: K convex subsets with non-overlapping interiors, revealing which subset contains the state → at most K convex parts covering [0,1]^m with pairwise disjoint interiors; states in the interior of a part get its signal, boundary states may randomize among the parts containing them; reason: Figure 3b allows randomization on partition boundaries; under a continuous prior the boundaries are null (footnote 6)
--   - encoding: OPT as a max → real supremum (iSup) over the policies of the class; reason: the values lie in [0, 1], the class is nonempty; attainment is Lemma 4.1 / Corollary 4.1
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Theorem 4.1, p. 14 (PDF 15)

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Theorem 4.1** (arXiv:2508.14196v4, p. 14). Assume a continuous prior `F` on `[0, 1]^m` and an
arbitrary (upper semicontinuous, `[0, 1]`-valued) interim utility `u`. For every `K ≥ m + 1` the
price of explainability of `K`-convex-partitional policies is
`PoE^convex(C_all, K) = inf_{I ∈ C_all} OPT^convex_I(K) / OPT_I(K) = 1/(m + 1)`.

**Formalization Note.** The infimum of ratios is stated without division (`OPT_I(K)` may be `0`):
(lower bound) `OPT^convex_I(K) ≥ OPT_I(K)/(m+1)` for every instance of the class; (upper bound)
for every `ε > 0` an instance of the class with `OPT_I(K) > 0` and
`OPT^convex_I(K) ≤ (1/(m+1) + ε) · OPT_I(K)`. "Continuous prior" is `IsContinuousPrior`:
absolutely continuous with full support on `[0, 1]^m`. -/
theorem theorem_4_1 (m : ℕ) (hm : 1 ≤ m) (K : ℕ) (hK : m + 1 ≤ K) :
    (∀ (F : Measure (Fin m → ℝ)) (u : (Fin m → ℝ) → ℝ),
        IsContinuousPrior (cube m) F → IsUtility (cube m) u →
          OPT F u K ≤ ((m : ℝ) + 1) * OPTconvex (cube m) F u K) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (F : Measure (Fin m → ℝ)) (u : (Fin m → ℝ) → ℝ),
        IsContinuousPrior (cube m) F ∧ IsUtility (cube m) u ∧ 0 < OPT F u K ∧
          OPTconvex (cube m) F u K ≤ (1 / ((m : ℝ) + 1) + ε) * OPT F u K) := by sorry

end ExplainInfoDesign
