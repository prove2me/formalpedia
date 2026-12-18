-- Prove2me | Theorems.hex_9b.hex_86.Thm_ExplainInfoDesign_lemma_4_3
-- name    : ExplainInfoDesign.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:10.3104+00:00
-- url     : https://prove2.me/theorems/9b864c05-115c-58a5-91f2-027101f5ccaa
-- title:
--   Lemma 4.3 — the maximal centroid-µ0 halfspace piece of a convex part carries at least the mass of signal s0
-- statement:
--   **Lemma 4.3.** $\int_{\theta\in P_i\cap H^*_i}dF(\theta)\ge\int_{\theta\in P_i}\pi^*(s_0\mid\theta)\,dF(\theta)$, where $H_i=\{(w,c)\in\mathbb R^{m+1}:\int_{\theta\in P_i,w^\top\theta\le c}\theta\,dF/\int_{\theta\in P_i,w^\top\theta\le c}dF=\mu_0\}$ and $H^*_i=\operatorname{argmax}_{(w,c)\in H_i}\int_{\theta\in P_i,w^\top\theta\le c}dF$.
--
--   Stated standalone: for a continuous prior $F$ on $[0,1]^m$ ($m\ge1$), a convex $P\subseteq[0,1]^m$, a measurable $\varphi:\mathbb R^m\to[0,1]$ (the role of $\pi^*(s_0\mid\cdot)$) with $\int_P\varphi\,dF>0$ and $F$-weighted centre of mass $\mu_0$ on $P$ ($\int_P\varphi(\theta)(\theta-\mu_0)\,dF=0$): a maximizer $H^*$ of $F(P\cap H)$ over the halfspaces $H$ whose intersection with $P$ has $F$-centre of mass $\mu_0$ exists, and every such maximizer satisfies $F(P\cap H^*)\ge\int_P\varphi\,dF$.
--
--   Differences from the source:
--   - reading: continuous prior F on [0,1]^m → IsContinuousPrior (cube m): a probability measure on [0,1]^m, absolutely continuous w.r.t. Lebesgue measure, with full support on [0,1]^m; reason: Section 2 defines the prior as absolutely continuous with full support on [0,1]; Section 4 carries it to [0,1]^m
--   - generalization: φ = π*(s_0 | ·), the best signal of the optimal (m+1)-pooling policy on its part P_i → any measurable [0, 1]-valued φ with ∫_P φ dF > 0 and F-centre of mass μ_0 on any convex P ⊆ [0,1]^m; reason: the proof (Appendix C.2) uses only these properties of π*(s_0 | ·); the paper's case is one instance
--   - generalization: H*_i := argmax over H_i (existence assumed) → the existence of a maximizer is part of the conclusion; reason: the conversion needs H*_i to exist; specializes to the printed inequality
--   - encoding: centre of mass as the quotient ∫θ dF / ∫dF = μ_0 → F(P ∩ H) > 0 and ∫_{P∩H} (θ − μ_0) dF = 0; reason: the quotient condition with a nonzero denominator
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 4.3, p. 18 (PDF 19); proof in Appendix C.2

import Mathlib
import Definitions.hex_f8.hex_f1.Def_ExplainInfoDesign_Halfspace
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 4.3** (arXiv:2508.14196v4, p. 18; proof in Appendix C.2). Let `P` be a convex part of
`[0, 1]^m`, `F` a continuous prior, and `φ = π*(s_0 | ·)` a measurable `[0, 1]`-valued function
with `∫_P φ dF > 0` whose `F`-weighted centre of mass on `P` is `μ_0`. Then among the halfspaces
`H` whose intersection with `P` has `F`-centre of mass `μ_0` there is one, `H*`, maximizing
`F(P ∩ H)`, and every such maximizer satisfies `∫_{P ∩ H*} dF ≥ ∫_P π*(s_0 | θ) dF(θ)`.

**Formalization Note.** Standalone form of the lemma: `φ` is any signal of any policy, not only
the best signal of the optimal `(m+1)`-pooling policy; existence of the maximizer, assumed by the
paper's definition of `H*_i`, is part of the conclusion. -/
theorem lemma_4_3 (m : ℕ) (hm : 1 ≤ m) (F : Measure (Fin m → ℝ))
    (hF : IsContinuousPrior (cube m) F) (P : Set (Fin m → ℝ)) (hPc : Convex ℝ P)
    (hP : P ⊆ cube m) (φ : (Fin m → ℝ) → ℝ) (hφm : Measurable φ) (hφ : ∀ θ, φ θ ∈ Icc (0 : ℝ) 1)
    (hpos : 0 < ∫ θ in P, φ θ ∂F) (μ₀ : Fin m → ℝ) (hμ₀ : ∫ θ in P, φ θ • (θ - μ₀) ∂F = 0) :
    (∃ (w : Fin m → ℝ) (c : ℝ), IsMaxCentroidHalfspace F P μ₀ w c) ∧
      ∀ (w : Fin m → ℝ) (c : ℝ), IsMaxCentroidHalfspace F P μ₀ w c →
        ∫ θ in P, φ θ ∂F ≤ F.real (P ∩ halfspace w c) := by sorry

end ExplainInfoDesign
