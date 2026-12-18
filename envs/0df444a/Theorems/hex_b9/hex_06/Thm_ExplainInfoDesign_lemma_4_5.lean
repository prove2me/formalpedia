-- Prove2me | Theorems.hex_b9.hex_06.Thm_ExplainInfoDesign_lemma_4_5
-- name    : ExplainInfoDesign.lemma_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:15.501691+00:00
-- url     : https://prove2.me/theorems/b906a184-d7c4-51c2-a5e6-cc86c79b04b0
-- title:
--   Lemma 4.5 — in the Section 4.1.2 instance every convex-partitional policy has U ≤ 1/(m+1) + mε
-- statement:
--   **Lemma 4.5.** In the instance of Section 4.1.2, for any convex-partitional $\pi^{\mathrm{convex}}$ (with any number of parts), $U(\pi^{\mathrm{convex}})\le\frac1{m+1}+m\varepsilon$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: x_1, …, x_{m+1} and the masses of Section 4.1.2 → points indexed by Fin (m+1); the prior Σ_i (1/(m+1) − ε) δ_{x_i} + (m+1)ε δ_{x_0}; reason: 0-based indexing; the same instance
--   - reading: K convex subsets with non-overlapping interiors, revealing which subset contains the state → at most K convex parts covering [0,1]^m with pairwise disjoint interiors; states in the interior of a part get its signal, boundary states may randomize among the parts containing them; reason: Figure 3b allows randomization on partition boundaries; under a continuous prior the boundaries are null (footnote 6)
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 4.5, p. 20 (PDF 21); proof in Appendix C.4

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
import Definitions.hex_30.hex_a4.Def_ExplainInfoDesign_TightInstance
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 4.5** (arXiv:2508.14196v4, p. 20; proof in Appendix C.4). In the instance of
Section 4.1.2, every convex-partitional policy (with any number of parts) has
`U(π^convex) ≤ 1/(m + 1) + m ε`. -/
theorem lemma_4_5 (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / ((m : ℝ) + 1)) (x : Fin (m + 1) → (Fin m → ℝ)) (hx : AffineIndependent ℝ x)
    (hxc : ∀ i, x i ∈ cube m) (K : ℕ) (π : Scheme (Fin m → ℝ) K)
    (hπ : IsConvexPartitional (cube m) π) :
    expUtil (tightPrior m ε x) (tightUtil m ε x) π ≤ 1 / ((m : ℝ) + 1) + m * ε := by sorry

end ExplainInfoDesign
