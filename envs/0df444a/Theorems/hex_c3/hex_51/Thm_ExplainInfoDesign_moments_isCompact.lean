-- Prove2me | Theorems.hex_c3.hex_51.Thm_ExplainInfoDesign_moments_isCompact
-- name    : ExplainInfoDesign.moments_isCompact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:37.434327+00:00
-- url     : https://prove2.me/theorems/c351c447-8b6a-5965-ba64-eb039c762793
-- title:
--   Compactness of the set of signal moment vectors
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $\Theta\subseteq E$ a compact set and $F$ a finite measure on $E$ concentrated on $\Theta$. For a $K$-signaling scheme $\pi$ (a measurable kernel $\theta\mapsto\pi(\cdot\mid\theta)\in\Delta(\{1,\dots,K\})$) put
--   $$M(\pi)=\Big(\textstyle\int\pi(s\mid\theta)\,dF(\theta),\ \int\pi(s\mid\theta)\,\theta\,dF(\theta)\Big)_{s=1}^{K}\in(\mathbb R\times E)^K,$$
--   the vector of (unnormalized) probabilities and first moments of the signals. Then the set $\{M(\pi):\pi\text{ a }K\text{-signaling scheme}\}$ is compact.
--
--   This is the compactness that makes the optimum of problem (6) over $\mathrm{MPC}(F,K)$ attained (Lemma 4.1): every quantity the designer cares about depends on $\pi$ only through $M(\pi)$.
--
--   **Formalization Note** The scheme is `Scheme E K`; the first coordinate is `sigProb F π s`.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Section 4.1.1 (pp. 15-17), compactness step behind Lemma 4.1

import Mathlib
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
open MeasureTheory Set

namespace ExplainInfoDesign

theorem moments_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    (Θ : Set E) (hΘ : IsCompact Θ) (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (K : ℕ) :
    IsCompact (Set.range fun π : Scheme E K => fun s : Fin K =>
      (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)) := by sorry

end ExplainInfoDesign
