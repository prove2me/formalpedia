-- Prove2me | Theorems.hex_72.hex_c8.Thm_ExplainInfoDesign_lemma_4_1
-- name    : ExplainInfoDesign.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:42.318341+00:00
-- url     : https://prove2.me/theorems/72c8f0ff-1ee7-5f70-b8ce-877a14d10de8
-- title:
--   Lemma 4.1 — problem (6) has an optimal solution at an extreme point of MPC(F, K)
-- statement:
--   **Lemma 4.1.** Problem (6), $\mathrm{OPT}_{\mathcal I}(K)=\max_{G\in\mathrm{MPC}(F,K)}U(G)$ with $U(G)=\int u\,dG$, has a solution $G^*$ that is an extreme point of the (non-convex) set $\mathrm{MPC}(F,K)$.
--
--   Here $F$ is a continuous prior on $[0,1]^m$ ($m\ge1$), $u$ an upper semicontinuous interim utility with values in $[0,1]$, $K\ge1$; extreme points are taken in the real vector space of finite signed measures on $\mathbb R^m$ (p. 16, Appendix C.1).
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - reading: continuous prior F on [0,1]^m → IsContinuousPrior (cube m): a probability measure on [0,1]^m, absolutely continuous w.r.t. Lebesgue measure, with full support on [0,1]^m; reason: Section 2 defines the prior as absolutely continuous with full support on [0,1]; Section 4 carries it to [0,1]^m
--   - encoding: a solution G* ∈ MPC(F, K) of (6) → a scheme π* with U(π*) = OPT_I(K) whose G_{π*} is an extreme point of MPC(F, K); reason: every G ∈ MPC(F, K) is some G_π, and U(G_π) = Σ_s Pr(s) u(μ_{π,s}) = U(π)
--   - encoding: K a positive integer (Section 2) → 1 ≤ K; reason: for K = 0 there is no scheme
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 4.1, p. 16 (PDF 17); proof in Appendix C.1

import Mathlib
import Definitions.hex_26.hex_fc.Def_ExplainInfoDesign_OptSignaling
import Definitions.hex_34.hex_fd.Def_ExplainInfoDesign_MPC
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 4.1** (arXiv:2508.14196v4, p. 16). Problem (6), `OPT_I(K) = max_{G ∈ MPC(F, K)} U(G)`,
has a solution `G*` that is an extreme point of `MPC(F, K)`.

**Formalization Note.** `G* = G_{π*}` for a `K`-signaling scheme `π*`, and `U(G_{π*}) = U(π*)`
(`U(G) = ∫ u dG`), so "a solution" is a scheme `π*` attaining `OPT_I(K)` whose MPC is an extreme
point (in the sense of p. 16, `Set.extremePoints`) of `MPC(F, K)` in the vector space of finite
signed measures. Hypotheses: the standing assumptions of Section 4.1 (continuous prior on
`[0, 1]^m`, u.s.c. `u`), `K ≥ 1`. -/
theorem lemma_4_1 (m : ℕ) (hm : 1 ≤ m) (F : Measure (Fin m → ℝ))
    (hF : IsContinuousPrior (cube m) F) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ π : Scheme (Fin m → ℝ) K, expUtil F u π = OPT F u K ∧
      gpi F π ∈ Set.extremePoints ℝ (MPC F K) := by sorry

end ExplainInfoDesign
