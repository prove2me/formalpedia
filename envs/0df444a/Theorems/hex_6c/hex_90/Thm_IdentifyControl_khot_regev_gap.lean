-- Prove2me | Theorems.hex_6c.hex_90.Thm_IdentifyControl_khot_regev_gap
-- name    : IdentifyControl.khot_regev_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:32:31.187895+00:00
-- url     : https://prove2.me/theorems/6c90f28d-b2e4-5fcf-88a4-02c79bfc2ed4
-- title:
--   Khot–Regev gap theorem: under UGC it is NP-hard to tell vertex covers $\le(\tfrac12+\delta)|V|$ from $\ge(1-\delta)|V|$
-- statement:
--   This is the main theorem of Khot and Regev for graphs ($k=2$), in its gap form.
--
--   Assume the Unique Games Conjecture, in the form $\mathrm{UGC}$ used throughout this mission. Let $\delta>0$. Then the following gap version of Vertex Cover is NP-hard under polynomial-time many-one (Karp) reductions. For every finite nonempty alphabet $\Sigma$ and every language $L\subseteq\Sigma^*$ in $\mathrm{NP}$, there is a polynomial-time map $x\mapsto G_x$ to undirected loopless multigraphs $G_x=(V_x,E_x)$ with at least one vertex such that:
--
--   1. if $x\in L$, then $G_x$ has a vertex cover of size at most $\left(\tfrac12+\delta\right)|V_x|$, i.e. an independent set of size at least $\left(\tfrac12-\delta\right)|V_x|$;
--   2. if $x\notin L$, then every vertex cover of $G_x$ has size at least $(1-\delta)|V_x|$, i.e. every independent set has size at most $\delta|V_x|$.
--
--   In Khot and Regev's words: given a graph that has an independent set of size $(1/2-\varepsilon)|V|$, it is hard to find an independent set of size $\varepsilon|V|$. It is the source of the factor $2-\varepsilon$ in Theorem 4.4. Together with $\mathrm P\ne\mathrm{NP}$ it rules out $(2-\varepsilon)$-approximations of Vertex Cover; that consequence is the theorem `IdentifyControl.vertex_cover_inapprox`.
--
--   **Formalization Note** A graph is coded as a Set Cover instance whose points are the edges and whose subsets are the vertices, with every point in exactly two subsets (`VC.IsGraph`). Multigraphs are allowed. The reduction is required to output at least one vertex, which excludes the degenerate empty graph; such a graph would satisfy both alternatives at once. Khot and Regev construct weighted hypergraphs, and the unweighted graphs stated here are obtained from them by the standard technique that the paper cites.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349 (CCC 2003); https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 1 (p. 2: 'given a k-uniform hypergraph that has an independent set of size 1-1/k-eps, it is hard to find an independent set of size eps'), Section 4 (p. 9: YES independent set of weight 1-1/k-2eps, NO no independent set of weight delta; unweighted by standard techniques), case k = 2. Cited in arXiv:2602.16311v1, proof of Theorem 4.4, p. 11.

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_9c.hex_69.Def_IdentifyControl_VertexCover

set_option autoImplicit false

namespace IdentifyControl

theorem khot_regev_gap (hUGC : UGC) (δ : ℝ) (hδ : 0 < δ) :
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'] (L : CookPvsNP.Lang Sym'),
      L ∈ CookPvsNP.NP Sym' →
        ∃ red : List Sym' → SetCoverThreshold.SetCover.SCInstance,
          CookPvsNP.PolyTimeComputable (fun x => (red x).encode) ∧
          ∀ x, VC.IsGraph (red x) ∧ 0 < (red x).sets.length ∧
            (x ∈ L → ∃ C, (red x).IsCover C ∧ (C.card : ℝ) ≤ (1 / 2 + δ) * (red x).sets.length) ∧
            (x ∉ L → ∀ C, (red x).IsCover C → (1 - δ) * (red x).sets.length ≤ C.card) := by sorry

end IdentifyControl
