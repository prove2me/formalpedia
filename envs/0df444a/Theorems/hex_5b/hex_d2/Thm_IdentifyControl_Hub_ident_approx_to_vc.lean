-- Prove2me | Theorems.hex_5b.hex_d2.Thm_IdentifyControl_Hub_ident_approx_to_vc
-- name    : IdentifyControl.Hub.ident_approx_to_vc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:11:21.901218+00:00
-- url     : https://prove2.me/theorems/5bd2b80e-1098-58b4-b8c0-0d3c4d457d05
-- title:
--   A $(2-\varepsilon)$-approximation for path-identifying sets in DAGs gives a $(2-\varepsilon/2)$-approximation for Vertex Cover
-- statement:
--   The reduction in the proof of Theorem 4.4, with a corrected gadget.
--
--   Let $\varepsilon > 0$. Suppose some polynomial-time algorithm, given a DAG $G$ and nodes $s, t$, always outputs an identifying set $S$ for $X^{\mathrm{path}}_{G,s,t}$ with
--
--   $$
--   |S| \le (2 - \varepsilon)\,|S'| \qquad \text{for every identifying set } S' .
--   $$
--
--   Then Vertex Cover is approximable in polynomial time within the ratio $2 - \varepsilon/2$, in value form.
--
--   Together with the Khot–Regev theorem this gives Theorem 4.4. The source applies its digraph (Fig. 1) and Claim 4.5 here. That digraph's upper bound $|E_s| + \ell k$ on the minimum identifying set is false (every identifying set has size at least about $\ell$ times the number of vertices), so this statement uses the hub gadget instead.
--
--   **Formalization Note** The identifying-set algorithm has the form of Theorem 4.4's hypothesis (polynomial time on `STInst.enc`, output `encSet S`, guarantee on DAG instances). Vertex Cover approximability is `IdentifyControl.VC.ApproximableWithin` from `IdentifyControl_VertexCover`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12), reduction from Vertex Cover (corrected: hub gadget, IdentifyControl_HubGadget)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_9c.hex_69.Def_IdentifyControl_VertexCover

set_option autoImplicit false

namespace IdentifyControl.Hub

theorem ident_approx_to_vc (ε : ℝ) (hε : 0 < ε) (A : List Sym → List Sym)
    (hA : CookPvsNP.PolyTimeComputable A)
    (hspec : ∀ I : STInst, I.G.toDigraph.IsDAG →
      ∃ S : Finset (Fin I.G.arcs.length), A I.enc = encSet S ∧
        IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S ∧
        ∀ S' : Finset (Fin I.G.arcs.length), IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S' →
          (S.card : ℝ) ≤ (2 - ε) * S'.card) :
    VC.ApproximableWithin (2 - ε / 2) := by sorry

end IdentifyControl.Hub
