-- Prove2me | Theorems.hex_8a.hex_b7.Thm_ExPostPrivacy_whitehouse_corollary_5_2
-- name    : ExPostPrivacy.whitehouse_corollary_5_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:00:23.999379+00:00
-- url     : https://prove2.me/theorems/8ab73011-cf10-590a-a2de-6ce73fa75f6d
-- title:
--   Whitehouse Corollary 5.2 — Matched Brownian and test charges
-- statement:
--   When the predictable test price equals a valid Brownian boundary, finite first-hit reports exceed twice the final boundary with probability at most $\beta$. Almost-sure termination gives a normalized ex-post guarantee.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Corollary 5.2, p. 9

import Definitions.hex_43.hex_01.Def_ExPostPrivacy_Reduced

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_corollary_5_2 {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    {X : Type} (adj : X → X → Prop) (f : X → Vec d)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hp : ∀ t, 0 < t → 0 ≤ ψ t)
    (β : ℝ) (hb : 0 ≤ β)
    (h : ∀ x x', adj x x' →
      Boundary T (sequenceLaw T B μ (f x)) (sequenceLaw T B μ (f x')) ψ β)
    (G : Trials X (Vec d)) (hs : G.sensitive adj) (ν : Measure (ℕ → ℝ)) (hn : Fresh ν)
    (matchPrice : ∀ n y, G.price n y = ψ (T.time n y)) :
    let M := fun x => sequenceLaw T B μ (f x)
    let L := G.release M ν
    let e := fun y : Report d => 2 * ψ (whenSeen T y)
    (∀ x x', adj x x' → L x {y | fails (L x) (L x') e y} ≤ ENNReal.ofReal β) ∧
    ((∀ x, ∀ᵐ z ∂(G.experiment M ν x), ∃ n, G.hit x z n) → Certified adj L e β) := by sorry

end ExPostPrivacy
