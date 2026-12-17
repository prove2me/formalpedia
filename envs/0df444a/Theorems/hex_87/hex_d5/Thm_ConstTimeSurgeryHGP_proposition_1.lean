-- Prove2me | Theorems.hex_87.hex_d5.Thm_ConstTimeSurgeryHGP_proposition_1
-- name    : ConstTimeSurgeryHGP.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:16.26851+00:00
-- url     : https://prove2.me/theorems/87d59fb1-3cf5-5d87-af97-51980522e36c
-- title:
--   Proposition 1: homology of the one-gadget cone $\operatorname{cone}(g[i])$
-- statement:
--   Let $C_\bullet=C_1\xrightarrow{\partial_C}C_0$ be a two-term complex, $c\in\ker\partial_C$ nonzero, and $g:G_\bullet\to C_\bullet$ a chain map from a three-term complex $G_1\to G_0\to G_{-1}$ satisfying gadget conditions 2 and 3 for $L=c$:
--
--   1. $H_0(G_\bullet)=0$ and $H_{-1}(G_\bullet)=0$;
--   2. $\ker\partial_{G,1}=\{0,\mathbf 1\}$ with $\mathbf 1\ne0$ the all-ones vector of $G_1$, and $g_1(\mathbf 1)=c$.
--
--   Then the maps induced by the inclusion $C_\bullet\subseteq\operatorname{cone}(g)$ satisfy:
--
--   $$
--   H_1(C_\bullet)\twoheadrightarrow H_1(\operatorname{cone}(g))\ \text{with kernel}\ \operatorname{span}\{c\},\qquad H_0(C_\bullet)\xrightarrow{\ \cong\ }H_0(\operatorname{cone}(g)).
--   $$
--
--   In particular $H_1(\operatorname{cone}(g))\cong H_1(C_\bullet)/\{c\}$ and $H_0(\operatorname{cone}(g))\cong H_0(C_\bullet)$: the gadget measures exactly the codeword $c$ and introduces no new logical degrees of freedom.
--
--   **Formalization Note** Surjectivity says every $k$-cycle of the cone is homologous to $(0,x)$ for a $k$-cycle $x$ of $C_\bullet$; the kernel clause says a $1$-cycle $x$ of $C_\bullet$ becomes a boundary of the cone iff $x$ or $x+c$ is a boundary of $C_\bullet$ (for a two-term complex, iff $x\in\{0,c\}$); the degree-0 kernel clause is injectivity.
--
--   Differences from the source:
--   - reading: $H_1(\operatorname{cone}(g[i]))\cong H_1(C_\bullet)/\{c_i\}$, $H_0(\operatorname{cone}(g[i]))\cong H_0(C_\bullet)$ → the maps induced by the inclusion are surjective with kernel $\operatorname{span}\{c\}$, resp. bijective; reason: these are the maps the proof constructs, and they give the stated isomorphisms.
--   - generalization: gadgets from Lemma 1 (conditions 1-5) → only conditions 2 and 3; reason: the proof uses only these (Appendix B, p. 27, applies Proposition 1 without condition 1); every gadget satisfying 1-5 satisfies them.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 1, p. 11 (proof pp. 11, eqs. (47)-(53))

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP

/-- Proposition 1 (arXiv:2603.02157v1, p. 11): for a classical two-term complex `C•`, a
nonzero `c ∈ ker ∂_C` and a three-term gadget `g : G• → C•` with gadget conditions 2 and 3 for
`L = c`, the inclusion `C• ⊆ cone(g)` induces a surjection `H_1(C•) → H_1(cone(g))` with kernel
`span{c}` (so `H_1(cone(g)) ≅ H_1(C•)/{c}`) and an isomorphism `H_0(C•) ≅ H_0(cone(g))`. -/
theorem proposition_1 {C G : BasedComplex} (hC : IsTwoTerm C) (c : C.Cell → ZMod 2)
    (hc : C.IsCycle 1 c) (hc0 : c ≠ 0) (g : ChainMap G C) (hG : IsThreeTerm G)
    (h2 : GadgetCond2 G) (h3 : GadgetCond3 g c) :
    (InclHomologySurjective g 1 ∧
        InclHomologyKernel g 1 (fun x => ∃ s : ZMod 2, C.IsBoundary 1 (x + s • c))) ∧
      (InclHomologySurjective g 0 ∧ InclHomologyKernel g 0 (fun x => C.IsBoundary 0 x)) := by sorry

end ConstTimeSurgeryHGP
