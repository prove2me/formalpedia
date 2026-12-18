-- Prove2me | Theorems.hex_6e.hex_a0.Thm_ExplainInfoDesign_lemma_4_2
-- name    : ExplainInfoDesign.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:18.74448+00:00
-- url     : https://prove2.me/theorems/6ea0fdb1-a4f8-5255-8528-32e6f805f67c
-- title:
--   Lemma 4.2 — every extreme point of MPC(F, K) is an (m+1)-pooling MPC
-- statement:
--   **Lemma 4.2** (adaptation of Kleiner et al., 2025, Proposition 1). Any extreme point $G$ of $\mathrm{MPC}(F,K)$ is an $(m+1)$-pooling MPC: $G=G_\pi$ for some $(m+1)$-pooling $K$-signaling scheme $\pi$ (Definition 4.1). $F$ is a continuous prior on $[0,1]^m$, $m\ge1$ (standing assumption of Section 4.1).
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - reading: continuous prior F on [0,1]^m → IsContinuousPrior (cube m): a probability measure on [0,1]^m, absolutely continuous w.r.t. Lebesgue measure, with full support on [0,1]^m; reason: Section 2 defines the prior as absolutely continuous with full support on [0,1]; Section 4 carries it to [0,1]^m
--   - reading: (m+1)-pooling: divides [0,1]^m into finitely many convex subsets, at most m+1 signals per subset with posterior means inside it → finitely many convex parts covering [0,1]^m with F-null pairwise overlaps; each signal assigned to one part and sent F-a.s. only there; at most m+1 signals of positive probability per part, their posterior means in the part; reason: a division of the state space is up to F-null boundaries; zero-probability signals are never sent
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 4.2, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_34.hex_fd.Def_ExplainInfoDesign_MPC
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 4.2** (adaptation of Kleiner et al., 2025, Proposition 1; arXiv:2508.14196v4, p. 17).
Any extreme point `G` of `MPC(F, K)` is an `(m + 1)`-pooling MPC: `G = G_π` for an
`(m + 1)`-pooling `K`-signaling scheme `π` (Definition 4.1). Standing assumption of Section 4.1:
continuous prior on `[0, 1]^m`. -/
theorem lemma_4_2 (m : ℕ) (hm : 1 ≤ m) (F : Measure (Fin m → ℝ))
    (hF : IsContinuousPrior (cube m) F) (K : ℕ) (G : SignedMeasure (Fin m → ℝ))
    (hG : G ∈ Set.extremePoints ℝ (MPC F K)) :
    ∃ π : Scheme (Fin m → ℝ) K, gpi F π = G ∧ IsPooling (m + 1) (cube m) F π := by sorry

end ExplainInfoDesign
