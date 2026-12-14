-- Prove2me | Theorems.hex_84.hex_c7.Thm_ModularHypQEC_s10b_cycle
-- name    : ModularHypQEC.s10b_cycle
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:42.469552+00:00
-- url     : https://prove2.me/theorems/84c7a565-f61b-537e-b9cf-0751a030af6d
-- title:
--   Section S10 B — an error with trivial syndrome has cycles as $C$-restrictions
-- statement:
--   For the colour code on a connected three-coloured triangulation $T^\triangle$ of a closed orientable surface of genus $\ge1$, every X error $x$ with trivial syndrome $Hx=0$ has a $C$-restriction $\mathrm{Res}_C(x)$ that is a cycle of the restricted lattice $R_C$ ($\partial_1\mathrm{Res}_C(x)=0$), for every colour $C\in\{R,G,B\}$.
--
--   Differences from the source:
--   - generalization: semi-hyperbolic colour codes $8.8.8$-$|F^\triangle|$-$L$ (Section S10 B heading) → every colour code on a connected three-coloured triangulation of a closed orientable surface of genus $\ge1$; reason: reading R7: the argument uses only the colour-code structure; every semi-hyperbolic colour code is such a triangulation
--   - encoding: the trivalent three-face-colourable tiling $T$ and the Z logical matrix $L$ → the dual triangulation $T^\triangle$; "$Lx\neq0$" as "$x$ is not a sum of X stabilizers"; reason: the same codes; for $Hx=0$ the two conditions agree for every Z logical matrix
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Section S10 B, SI p. 78 (PDF 97)

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ModularHypQEC

/-- **Section S10 B, trivial syndrome gives cycles**, arXiv:2610.03682v1, SI p. 78 (PDF 97).

For the colour code on a connected three-coloured triangulation of a closed orientable surface
of genus `≥ 1`, every X error `x` with trivial syndrome `Hx = 0` has a `C`-restriction that is a
cycle of the restricted lattice `R_C` for every colour `C`. -/
theorem s10b_cycle (T : ColourTriangulation) (hT : T.IsColourCodeSurface) (x : T.F → ZMod 2) (hx : T.Hmul x = 0) (C : Fin 3) :
    (T.restricted C).IsCycle (T.res C x) := by sorry

end ModularHypQEC
