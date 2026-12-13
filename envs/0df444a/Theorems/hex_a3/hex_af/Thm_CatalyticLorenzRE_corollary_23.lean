-- Prove2me | Theorems.hex_a3.hex_af.Thm_CatalyticLorenzRE_corollary_23
-- name    : CatalyticLorenzRE.corollary_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:59.476751+00:00
-- url     : https://prove2.me/theorems/a3af5495-832e-50d6-854d-70a29fec4f80
-- title:
--   Corollary 23 — Lorenz order ⇔ convex order of the layer-cake measures
-- statement:
--   **Corollary 23.** Let $(\rho,\sigma)$, $(\rho',\sigma')$ be finite-dimensional state pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, $\operatorname{supp}\rho'\subseteq\operatorname{supp}\sigma'$, and $\mu,\nu$ their layer-cake measures. Then $(\rho,\sigma)\succ_L(\rho',\sigma')$ iff $\mu\succ\nu$ in convex order: $\int\varphi\,d\mu\ge\int\varphi\,d\nu$ for every convex $\varphi:[0,\infty)\to\mathbb R$ (integrable for both measures).
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: convex order of probability measures on [0,∞) → `ConvexOrderGE μ ν`: ∫ φ dν ⩽ ∫ φ dμ for every φ convex on Ici 0 and integrable for μ and ν; reason: both measures have bounded support here, so every convex φ on [0,∞) is integrable for both; the integrability clause excludes nothing
--   - encoding: dµ_{ρ,σ}, dµ_{ρ′,σ′} → any measures satisfying `IsLayerCake` (existence is a conjunct of lemma_22); reason: the predicate determines the measure uniquely (tail on (0,∞) plus total mass)
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Corollary 23, p. 36

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Corollary 23** (arXiv:2607.01712v4, Corollary 23 and (H.18), p. 36). Let
`supp ρ ⊆ supp σ` and `supp ρ' ⊆ supp σ'`. Then `(ρ, σ) ≻_L (ρ', σ')` iff
`dµ_{ρ,σ} ≻ dµ_{ρ',σ'}` in convex order. -/
theorem corollary_23 (A B : Pair) (hA : A.IsQ) (hB : B.IsQ) (μ ν : Measure ℝ)
    (hμ : IsLayerCake A μ) (hν : IsLayerCake B ν) :
    LorenzGE A B ↔ ConvexOrderGE μ ν := by sorry

end CatalyticLorenzRE
