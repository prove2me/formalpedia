-- Prove2me | Theorems.hex_ab.hex_c4.Thm_ModularHypQEC_s10b_two_colors
-- name    : ModularHypQEC.s10b_two_colors
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:42.154568+00:00
-- url     : https://prove2.me/theorems/abc44068-826b-51c1-ba0b-54127c70349c
-- title:
--   Section S10 B, Step 3 — a logical error has a homologically non-trivial restriction in at least two colours
-- statement:
--   For the colour code on a connected three-coloured triangulation $T^\triangle$ of a closed orientable surface of genus $\ge1$, every logical X error $x$ — trivial syndrome $Hx=0$ and non-trivial logical action $Lx\neq0$ — has a $C$-restriction $\mathrm{Res}_C(x)$ that is homologically non-trivial in $R_C$ (not the boundary of a set of faces of $R_C$) for at least two of the three colours $C\in\{R,G,B\}$.
--
--   Differences from the source:
--   - generalization: semi-hyperbolic colour codes $8.8.8$-$|F^\triangle|$-$L$ (Section S10 B heading) → every colour code on a connected three-coloured triangulation of a closed orientable surface of genus $\ge1$; reason: reading R7: the argument uses only the colour-code structure; every semi-hyperbolic colour code is such a triangulation
--   - encoding: the trivalent three-face-colourable tiling $T$ and the Z logical matrix $L$ → the dual triangulation $T^\triangle$; "$Lx\neq0$" as "$x$ is not a sum of X stabilizers"; reason: the same codes; for $Hx=0$ the two conditions agree for every Z logical matrix
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Section S10 B, Step 3, SI p. 78 (PDF 97)

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ModularHypQEC

open Classical in
/-- **Section S10 B, Step 3 (two non-trivial colours)**, arXiv:2610.03682v1, SI p. 78 (PDF 97).

For the colour code on a connected three-coloured triangulation of a closed orientable surface
of genus `≥ 1`, a logical X error `x` (trivial syndrome `Hx = 0` and non-trivial logical action
`Lx ≠ 0`) has a `C`-restriction that is homologically non-trivial in `R_C` for at least two of
the three colours `C`. -/
theorem s10b_two_colors (T : ColourTriangulation) (hT : T.IsColourCodeSurface) (x : T.F → ZMod 2) (hx : T.Hmul x = 0)
    (hL : T.NontrivialLogical x) :
    2 ≤ (Finset.univ.filter fun C : Fin 3 =>
      ¬ (T.restricted C).IsBoundary (T.res C x)).card := by sorry

end ModularHypQEC
