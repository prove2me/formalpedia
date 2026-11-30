-- Prove2me | Theorems.hex_8e.hex_9a.Thm_WeightedThreeSetPacking_Main_core_guarantee
-- name    : WeightedThreeSetPacking.Main.core_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:06:15.102536+00:00
-- url     : https://prove2.me/theorems/8e9a522a-06f4-5eaa-8d83-3dda13655820
-- title:
--   Two-phase core: $2w(O)\le(4-c)\,w(A^+)$
-- statement:
--   Let $\mathcal E$ be a finite family of nonempty sets of size at most $3$, with weights $w(F)>0$ for $F\in\mathcal E$. Let $A^+$ be the output of the two-phase core (Algorithm 1) on $(\mathcal E,w)$. Phase I is square local search with exchange radius $s_0$; Phase II applies the compatible repairs.
--
--   Then $A^+$ is a packing in $\mathcal E$, and every packing $O\subseteq\mathcal E$ satisfies
--   $$2\,w(O)\ \le\ (4-c)\,w(A^+),\qquad c=\frac{773}{1250}.$$
--
--   This combines the augmented structural inequality $2w(O)\le(4-c)w(A)+aG(A,O)$ for the Phase I packing $A$ with the repair guarantee $G(A,O)\le 5.5\,\Delta_{\rm rep}$, using $5.5a<4-c$. Applied to scaled integral weights, it is the guarantee that the polynomial wrapper of Algorithm 2 relies on.
--
--   **Formalization Note** $O$ ranges over all packings, not only optimal ones; the weights are arbitrary positive reals.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, Algorithm 1 (p. 11); proof of the approximation guarantee in Theorem 1.1 combining Theorem 4.8 and Lemma 4.10, p. 24

import Definitions.hex_3c.hex_9d.Def_WeightedThreeSetPacking_Main_Algorithm

namespace WeightedThreeSetPacking.Main

/-- Tong and Xu, arXiv:2610.10036v1, guarantee of the two-phase core (Algorithm 1):
Theorem 4.8 and Lemma 4.10 combined, proof of Theorem 1.1, p. 24. -/
theorem core_guarantee (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (hE : ∀ F ∈ E, F.Nonempty ∧ F.card ≤ 3) (hw : ∀ F ∈ E, 0 < w F) :
    HyperMatchDelay.Batching.IsMatching E (twoPhaseCore E w) ∧
    ∀ O, HyperMatchDelay.Batching.IsMatching E O →
      2 * hyperWeight w O ≤ (4 - c) * hyperWeight w (twoPhaseCore E w) := by sorry

end WeightedThreeSetPacking.Main
