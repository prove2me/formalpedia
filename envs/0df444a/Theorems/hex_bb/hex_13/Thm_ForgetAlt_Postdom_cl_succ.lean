-- Prove2me | Theorems.hex_bb.hex_13.Thm_ForgetAlt_Postdom_cl_succ
-- name    : ForgetAlt.Postdom.cl_succ
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:03:51.407866+00:00
-- url     : https://prove2.me/theorems/bb135f55-29b7-5270-b06a-4a63edea1716
-- title:
--   Property (C1): out-neighbours of a non-root stay in its class
-- statement:
--   Let $K$ be a finite DAG and let $(x,y)$ be an arc of $K$. If $x$ is not the root of its postdominator class, i.e. $\mathrm{cl}_K(x)\neq x$, then
--
--   $$\mathrm{cl}_K(y)=\mathrm{cl}_K(x).$$
--
--   This is property (C1) of the paper: every out-neighbour of a vertex of $C_K(r)\setminus\{r\}$ belongs to $C_K(r)$. Consequently a path from a vertex of $C_K(r)$ to a sink meets $C_K(r)$ in a prefix ending at $r$.
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1676.pdf, Section 3.1.2, property (C1), printed p.16 (PDF p.17)

import Mathlib
import Definitions.hex_ed.hex_91.Def_ForgetAlt_Postdom

namespace ForgetAlt.Postdom

theorem cl_succ {W : Type} [Finite W] (adj : W → W → Prop)
    (hac : ∀ a, ¬ Relation.TransGen adj a a) (x y : W) (hxy : adj x y)
    (hx : ForgetAlt.cl adj x ≠ x) : ForgetAlt.cl adj y = ForgetAlt.cl adj x := by sorry

end ForgetAlt.Postdom
