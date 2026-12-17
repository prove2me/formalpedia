-- Prove2me | Theorems.hex_d5.hex_74.Thm_ConstTimeSurgeryHGP_proposition_3
-- name    : ConstTimeSurgeryHGP.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:14.859411+00:00
-- url     : https://prove2.me/theorems/d574b51b-6265-5cbb-ab60-45e5e794ab94
-- title:
--   Proposition 3: $d^0(\operatorname{cone}(\bar g))\ge d$
-- statement:
--   Let $C_\bullet=C_1\xrightarrow{\partial_C}C_0$ be a two-term complex and, for $i\in[t]$, let $g[i]:G[i]_\bullet\to C_\bullet$ be chain maps from three-term complexes $G[i]_1\to G[i]_0\to G[i]_{-1}$ with $H_0(G[i]_\bullet)=0$ and $H_{-1}(G[i]_\bullet)=0$ (gadget condition 2). Let $\bar g=\sum_i g'[i]$. For every natural number $d\le d^0(C_\bullet)$,
--
--   $$
--   d^0(\operatorname{cone}(\bar g))\ge d .
--   $$
--
--   Here $d^0(C_\bullet)$ is the minimum weight of a nonzero vector of $\ker\partial_C^{\top}$, the distance $d_{C^\top}$ of the transpose code. The bound is one of the two inputs to the $X$-distance of the compacted code (Proposition 5).
--
--   **Formalization Note** Distances are in $\mathbb N\cup\{\infty\}$ with $\infty$ for trivial cohomology.
--
--   Differences from the source:
--   - generalization: $d$ is the distance of the hypergraph product code → any natural $d\le d^0(C_\bullet)$; reason: the proof uses only $|h|\ge d$ for nonzero $h\in\ker\delta_C$, i.e. $d\le d^0(C_\bullet)=d_{C^\top}$, which the paper's $d$ satisfies by (32).
--   - generalization: gadgets from Lemma 1 for linearly independent $c_i$ → any family of three-term complexes and chain maps satisfying condition 2; reason: the proof uses only condition 2; the paper's gadgets satisfy it.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 3, p. 13

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP

/-- Proposition 3 (arXiv:2603.02157v1, p. 13): for any finite family of three-term gadgets
`g[i] : G[i]• → C•` into a classical two-term complex satisfying gadget condition 2, and every
natural `d ≤ d^0(C•)`, the compacted 1D cone has `d^0(cone(ḡ)) ≥ d`. -/
theorem proposition_3 {C : BasedComplex} (hC : IsTwoTerm C) {t : ℕ}
    {G : Fin t → BasedComplex} (g : ∀ i, ChainMap (G i) C) (hG : ∀ i, IsThreeTerm (G i))
    (h2 : ∀ i, GadgetCond2 (G i)) (d : ℕ) (hd : (d : ℕ∞) ≤ C.cosysDist 0) :
    (d : ℕ∞) ≤ (cone (sumMap g)).cosysDist 0 := by sorry

end ConstTimeSurgeryHGP
