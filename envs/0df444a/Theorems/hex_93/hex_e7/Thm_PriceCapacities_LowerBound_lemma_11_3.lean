-- Prove2me | Theorems.hex_93.hex_e7.Thm_PriceCapacities_LowerBound_lemma_11_3
-- name    : PriceCapacities.LowerBound.lemma_11_3
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-28T01:54:45.558903+00:00
-- url     : https://prove2.me/theorems/93e7ca49-f1a5-4835-8c56-d4fd19852374
-- title:
--   Lemma 11.3 — one-cell hardness for squared distances
-- statement:
--   Let $d=r+1\ge8$ be even and let $N=2^r$ be the number of antipodal pairs of normalized sign vectors. For $\ell>0$, $0<\delta\le1$ and $J\ge1$, there are rational pattern weights in $(1,2)$ for which every nonnegative weighted sum of at most $$\left\lfloor\frac{N}{100d\log(2JNd/\delta)}\right\rfloor$$ admissible quadratic cell kernels has mean absolute error strictly exceeding $\ell\delta\sqrt N/(100d^3)$ over the sign directions. Each kernel has the per-representative parameters and weight constraints of the one-cell model. This is the squared-distance result used in Section 11.1.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Section 11. https://github.com/sudarshanshy/capacitated-coresets-lean/blob/54b6ee5f3275d21e77246f3ab4ab7e2d0d207ae5/source/Capacitated_Coresets_28.pdf

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
open CapacitatedCoresets

namespace PriceCapacities.LowerBound

theorem lemma_11_3 (r : ℕ) (heven : Even (r+1)) (hd : 8 ≤ r+1)
    (ell δ A : ℝ) (he : 0 < ell) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (J : ℕ) (hJ : 1 ≤ J)
    (c₀ : ℝ) :
    ∃ w : PatternIndex r → ℚ, (∀ x, 1 < (w x : ℝ) ∧ (w x : ℝ) < 2) ∧
      CellHardness r 1 ell c₀ (4*J*Fintype.card (PatternIndex r))
        (cellForcedError r 1 ell δ A) (cellThreshold 2 J r δ) (cellTarget r 1 ell δ A w) := by sorry

end PriceCapacities.LowerBound
