-- Prove2me | Theorems.hex_a3.hex_b5.Thm_ContiguousCake597_Approximate_HD_baseCol_sound
-- name    : ContiguousCake597.Approximate.HD.baseCol_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:45.14429+00:00
-- url     : https://prove2.me/theorems/a3b5ad40-e65b-4f58-ac67-cb71948acec5
-- title:
--   Panchromatic cubes of the base colouring sit at endpoints
-- statement:
--   Let $G$ be a line graph with $V\ge1$ in which vertex $0$ has no predecessor. If the unit cube with lower corner $p$ is panchromatic for the base colouring $C_G$, then
--   $$w=\Big\lfloor\frac{\lfloor (p_0+1)/4\rfloor-1}{6}\Big\rfloor$$
--   is an endpoint of $G$.
--
--   The proof first localizes: a cube in the box of a lattice point $A$ only sees the block of $A$ and the tubes of the edges at $A$. A finite check over all local types then shows that panchromatic cubes occur only at lattice points of degree $1$. Finally, the degree-$1$ lattice points are the ports of endpoints, together with the clean start of the lead.
--
--   **Formalization Note** The hypotheses $V\ge1$ and $\mathrm{prv}(0)=\mathrm{none}$ are necessary. Without them a line graph can have no endpoint at all (for example the $2$-cycle $0\rightleftarrows1$), while every Sperner colouring has a panchromatic cube.
-- source:
--   3D Sperner colouring of a line graph (Chen–Deng 2009 / DGP 2009 style tube embedding), referenced in DFHM arXiv:2209.15149 Remark 3; cited chain in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_6d.hex_71.Def_ContiguousCake597_Approximate_HDBase

namespace ContiguousCake597.Approximate.HD

theorem baseCol_sound (G : LineGraph) (hV : 0 < G.V) (h0 : G.prv 0 = none) (p : Fin 3 → ℕ) (h : (baseCol G).PanCube p) :
    G.End (((p 0 + 1) / 4 - 1) / 6) := by sorry

end ContiguousCake597.Approximate.HD
