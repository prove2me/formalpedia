-- Prove2me | Theorems.hex_c9.hex_88.Thm_OAI_Release075_Discrete_Path_shortBypass_triangle
-- name    : OAI.Release075.Discrete.Path.shortBypass_triangle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T08:33:37.808929+00:00
-- url     : https://prove2.me/theorems/c988a27c-0250-4b02-8387-1fb15ea24e11
-- title:
--   Fat points of thin triangles have short bypasses
-- statement:
--   Let $d$ be a metric on $V$ with values in $\mathbb N$, geodesic in the sense that any two points are joined by a discrete path of length $d(a,b)$ (consecutive points at distance $\le1$). For geodesics $p:a\to b$, $q:b\to c$, $s:a\to c$, the triangle is $T$-near if every point of each side lies within $T$ of a point of one of the other two sides. A short bypass of size $K$ around $o$ at radius $T$ is a geodesic through $o$ together with a return path between its endpoints that stays at distance $\ge T$ from $o$, of total length at most $K$. If the triangle is $T$-near and a point $o$ on $p$ has distance at least $T$ from every point of $q$ and $s$, then there is a short bypass around $o$ at radius $T$ of size
--   $$
--   1000\,(T+1).
--   $$
--
--   The constant is not optimized; only its linearity in $T$ matters.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Hyperbolic/ThinTriangles.lean#L243-L272

import Mathlib
import Definitions.hex_18.hex_ee.Def_TorsionFreeHyperbolic
import Definitions.hex_d0.hex_e3.Def_OAI_GroupTheory_Hyperbolic_MatrixRank
import Definitions.hex_cb.hex_ba.Def_OAI_GroupTheory_Hyperbolic_Incidence
import Definitions.hex_5a.hex_e3.Def_OAI_GroupTheory_Hyperbolic_Presentation
import Definitions.hex_50.hex_cc.Def_OAI_GroupTheory_Hyperbolic_WordPaths
import Definitions.hex_ba.hex_8d.Def_OAI_GroupTheory_Hyperbolic_PermutationCycles
import Definitions.hex_88.hex_ee.Def_OAI_GroupTheory_Hyperbolic_Planarity
import Definitions.hex_ba.hex_45.Def_OAI_GroupTheory_Hyperbolic_RePairing
import Definitions.hex_a2.hex_4b.Def_OAI_GroupTheory_Hyperbolic_TriangleFilling
import Definitions.hex_ff.hex_17.Def_OAI_GroupTheory_Hyperbolic_Words
import Definitions.hex_8b.hex_10.Def_OAI_GroupTheory_Hyperbolic_Dipoles
import Definitions.hex_78.hex_fa.Def_OAI_GroupTheory_Hyperbolic_Ribbons
import Definitions.hex_83.hex_f0.Def_OAI_GroupTheory_Hyperbolic_Links
import Definitions.hex_53.hex_c2.Def_OAI_GroupTheory_Hyperbolic_LiftedFilling
import Definitions.hex_af.hex_93.Def_OAI_GroupTheory_Hyperbolic_Spheres
import Definitions.hex_2d.hex_ed.Def_OAI_GroupTheory_Hyperbolic_FullFilling
import Definitions.hex_98.hex_68.Def_OAI_GroupTheory_Hyperbolic_FullGluing
import Definitions.hex_d9.hex_ec.Def_OAI_GroupTheory_Hyperbolic_Chains
import Definitions.hex_b9.hex_80.Def_OAI_GroupTheory_Hyperbolic_CyclicAction
import Definitions.hex_05.hex_4f.Def_OAI_GroupTheory_Hyperbolic_FullChains
import Definitions.hex_b1.hex_9b.Def_OAI_GroupTheory_Hyperbolic_BasedWords
import Definitions.hex_57.hex_7d.Def_OAI_GroupTheory_Hyperbolic_DiscreteMetric
import Definitions.hex_32.hex_96.Def_OAI_GroupTheory_Hyperbolic_ThinTriangles

open OAI OAI.Release075 OAI.Release075.Discrete OAI.Release075.Discrete.Path
variable {V : Type} {M : Metric V}
variable {a b c : V}

theorem OAI.Release075.Discrete.Path.shortBypass_triangle (hgeo : GeodesicSpace M)
    {p : Path M a b} {q : Path M b c} {s : Path M a c}
    (hp : p.Geodesic) (hq : q.Geodesic) (hs : s.Geodesic)
    {T : ℕ} (hthin : TriangleNear T p q s) {o : V} (ho : p.Mem o)
    (hfar : ∀ x, q.Mem x ∨ s.Mem x → T ≤ M.dist o x) :
    ShortBypass M T o (1000*(T+1)) := by sorry
