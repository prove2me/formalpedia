-- Prove2me | Theorems.hex_5b.hex_87.Thm_AutomaticSelfReduction_Lifting_canon_kernel
-- name    : AutomaticSelfReduction.Lifting.canon_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:21:37.506779+00:00
-- url     : https://prove2.me/theorems/5b875aee-6f33-59b2-a773-7ef3cfa62b89
-- title:
--   Product form of the conditional output law in the canonical tree
-- statement:
--   In the canonical tree model (definition `AutomaticSelfReduction_Lifting_Canon`), let the root $v$ have degree $\delta$, let its children have degree $\Delta$, and let $A$ be a $(t+1)$-round white algorithm with shared randomness $(S,\mu)$; assume $\delta=0$ or $\Delta>0$. There are numbers $p_{j,\ell}(s,x)$, probability vectors in $\ell$ and measurable in $(s,x)$, such that for every $F(s,x,Z)\in[0,\infty]$ measurable in $(s,x)$,
--
--   $$
--   \mathbb E\bigl[F(s,x,X)\bigr]=\mathbb E\Bigl[\sum_{Z}\prod_{j=1}^{\delta}p_{j,Z_j}(s,x)\,F(s,x,Z)\Bigr],
--   $$
--
--   where the expectation is over $s\sim\mu$ and the canonical random tree, $x$ is the state of the root after $t$ rounds and $X_j$ is the label output by $A$ at the child on port $j$ towards the root.
--
--   The point is that the part of the tree seen by the root after $t$ rounds and the unseen deeper parts of the different branches are independent, so the labels are conditionally independent given $x$.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, proof of Lemma 5.3 (printed p. 14): independence of the outputs given $B_{T-1}(v)$ when the neighbourhoods $B_T(u)\setminus B_{T-1}(v)$ of distinct neighbours are disjoint

import Definitions.hex_f7.hex_2c.Def_AutomaticSelfReduction_Lifting_Canon
import Definitions.hex_26.hex_3a.Def_AutomaticSelfReduction_Lifting_Discrepancy

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem canon_kernel {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {L : Type} [Fintype L] [DecidableEq L] {Δ δ t : ℕ} (hdeg : δ = 0 ∨ 0 < Δ) [Nonempty L]
    (A : Algorithm S L Δ δ (t + 1)) :
    ∃ p : S → State δ Δ t → Fin δ → L → ℝ,
      (∀ s x, IsProbVectors (p s x)) ∧
      (∀ j ℓ, Measurable (fun z : S × State δ Δ t => p z.1 z.2 j ℓ)) ∧
      ∀ F : S → State δ Δ t → (Fin δ → L) → ENNReal,
        (∀ Z, Measurable (fun z : S × State δ Δ t => F z.1 z.2 Z)) →
        ∫⁻ z, F z.1 (rstate t z.2.1 z.2.2) (fun j => clabel A z.1 z.2.1 z.2.2 j)
            ∂(μ.prod (rootMeasure δ Δ t)) =
        ∫⁻ z, ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (p z.1 (rstate t z.2.1 z.2.2)) Z) *
            F z.1 (rstate t z.2.1 z.2.2) Z ∂(μ.prod (rootMeasure δ Δ t)) := by sorry

end AutomaticSelfReduction.Lifting
