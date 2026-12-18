-- Prove2me | Theorems.hex_b5.hex_e3.Thm_ExplainInfoDesign_conversion_4_1_1
-- name    : ExplainInfoDesign.conversion_4_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:19.884478+00:00
-- url     : https://prove2.me/theorems/b5e3933f-df69-58af-ab3f-a82c6016fda2
-- title:
--   Section 4.1.1 conversion — an (m+1)-pooling K-signaling scheme converts into a K-convex-partitional policy keeping 1/(m+1) of its utility
-- statement:
--   **Conversion of Section 4.1.1** (unnumbered; the introduction calls it "of independent interest"). Let $F$ be a continuous prior on $[0,1]^m$ ($m\ge1$), $u$ an upper semicontinuous interim utility with values in $[0,1]$, and $\pi^*$ an $(m+1)$-pooling $K$-signaling scheme. Splitting each convex part $P_i$ where $\pi^*$ sends at least two signals into $P_i\cap H^*_i$ and $P_i\setminus H^*_i$ gives a $K$-convex-partitional policy $\pi^{\mathrm{convex}}$ with
--   $$U(\pi^{\mathrm{convex}})\ge\frac1{m+1}U(\pi^*).$$
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - reading: continuous prior F on [0,1]^m → IsContinuousPrior (cube m): a probability measure on [0,1]^m, absolutely continuous w.r.t. Lebesgue measure, with full support on [0,1]^m; reason: Section 2 defines the prior as absolutely continuous with full support on [0,1]; Section 4 carries it to [0,1]^m
--   - reading: K convex subsets with non-overlapping interiors, revealing which subset contains the state → at most K convex parts covering [0,1]^m with pairwise disjoint interiors; states in the interior of a part get its signal, boundary states may randomize among the parts containing them; reason: Figure 3b allows randomization on partition boundaries; under a continuous prior the boundaries are null (footnote 6)
--   - generalization: π* the optimal (m+1)-pooling K-signaling scheme of Corollary 4.1 → every (m+1)-pooling K-signaling scheme π*; reason: the conversion argument never uses optimality; the paper's π* is one instance
--   - encoding: U(π^convex) ≥ U(π*)/(m+1) → U(π*) ≤ (m+1) · U(π^convex); reason: the same inequality multiplied by m + 1 > 0
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Section 4.1.1 conversion (unnumbered), pp. 17-19 (PDF 18-20)

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Section 4.1.1 conversion** (unnumbered; arXiv:2508.14196v4, pp. 17-19). An `(m + 1)`-pooling
`K`-signaling scheme `π*` can be converted into a `K`-convex-partitional policy `π^convex` (each
convex part `P_i` where `π*` sends at least two signals is split into `P_i ∩ H*_i` and
`P_i \ H*_i`) with `U(π^convex) ≥ U(π*)/(m + 1)`. The introduction (p. 4) calls this conversion
"of independent interest".

**Formalization Note.** Stated for every `(m+1)`-pooling scheme (the paper applies it to the
optimal one of Corollary 4.1), under the standing continuous prior on `[0, 1]^m`. -/
theorem conversion_4_1_1 (m : ℕ) (hm : 1 ≤ m) (F : Measure (Fin m → ℝ))
    (hF : IsContinuousPrior (cube m) F) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (π : Scheme (Fin m → ℝ) K) (hπ : IsPooling (m + 1) (cube m) F π) :
    ∃ πc : Scheme (Fin m → ℝ) K, IsConvexPartitional (cube m) πc ∧
      expUtil F u π ≤ ((m : ℝ) + 1) * expUtil F u πc := by sorry

end ExplainInfoDesign
