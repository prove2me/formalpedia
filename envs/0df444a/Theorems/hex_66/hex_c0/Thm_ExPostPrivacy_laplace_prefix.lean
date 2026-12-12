-- Prove2me | Theorems.hex_66.hex_c0.Thm_ExPostPrivacy_laplace_prefix
-- name    : ExPostPrivacy.laplace_prefix
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:51:43.588665+00:00
-- url     : https://prove2.me/theorems/66c03ccc-5364-5499-a460-4c4da7f6217f
-- title:
--   Laplace refinement costs only the last scale
-- statement:
--   For $\ell_1$ sensitivity at most $D>0$, every prefix through $n$ is $(D/t_n,0)$-DP and almost surely no prefix exceeds its own charge.
-- source:
--   Ligett et al. https://arxiv.org/pdf/1705.10829 Theorem 2.7, Whitehouse et al. https://arxiv.org/pdf/2206.07234 Proposition 4.2 on a fixed grid

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem laplace_prefix {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (D : ℝ) (hD : 0 < D) (hf : ∀ x x', adj x x' → ∑ i, |f x i - f x' i| ≤ D)
    (g : Schedule) (μ : Measure (Trace d)) (hm : LaplacePath g μ) :
    PrefixBound adj (fun x => shifted μ (f x)) (fun n => D / g.t n) 0 ∧
    ∀ n, ContinualCounting.IsApproxDP adj
      (prefixLaw (fun x => shifted μ (f x)) n) (D / g.t n) 0 := by sorry

end ExPostPrivacy
