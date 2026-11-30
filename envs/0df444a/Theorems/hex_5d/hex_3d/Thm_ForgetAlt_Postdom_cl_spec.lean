-- Prove2me | Theorems.hex_5d.hex_3d.Thm_ForgetAlt_Postdom_cl_spec
-- name    : ForgetAlt.Postdom.cl_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:03:49.812398+00:00
-- url     : https://prove2.me/theorems/5d3df515-d966-5805-859d-76b0ea31aa8d
-- title:
--   The last postdominator exists in a finite DAG
-- statement:
--   Let $K$ be a finite directed acyclic graph, given by an arc relation on a finite vertex set $W$. For a vertex $x$, a vertex $b$ *postdominates* $x$ if every directed path from $x$ to a sink of $K$ contains $b$. The paper (p.16) observes that the postdominators of $x$ are totally ordered and calls the last one $\mathrm{cl}_K(x)$.
--
--   This statement says that $\mathrm{cl}_K(x)$, as defined by choice in the formalization, really is a last postdominator of $x$: it postdominates $x$, and the only vertex postdominating $\mathrm{cl}_K(x)$ is $\mathrm{cl}_K(x)$ itself.
--
--   It is the basic existence fact behind the postdominator classes $C_K(r)=\{x \mid \mathrm{cl}_K(x)=r\}$ used in Lemma 3.1 and Section 3.5.
--
--   **Formalization Note** Acyclicity is stated as: no vertex reaches itself by a nonempty chain of arcs (`Relation.TransGen`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1676.pdf, Section 3.1.2, printed p.16 (PDF p.17): definition of $\mathrm{cl}_K$

import Mathlib
import Definitions.hex_ed.hex_91.Def_ForgetAlt_Postdom

namespace ForgetAlt.Postdom

theorem cl_spec {W : Type} [Finite W] (adj : W → W → Prop)
    (hac : ∀ a, ¬ Relation.TransGen adj a a) (x : W) :
    ForgetAlt.IsLastPostdom adj x (ForgetAlt.cl adj x) := by sorry

end ForgetAlt.Postdom
