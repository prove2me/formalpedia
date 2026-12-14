-- Prove2me | Theorems.hex_51.hex_bb.Thm_ModularHypQEC_eq_S61
-- name    : ModularHypQEC.eq_S61
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:40.830494+00:00
-- url     : https://prove2.me/theorems/51bbea7b-7664-588c-96e3-b623cec8549b
-- title:
--   Eq. (S61) (Section S10 B) — $|\mathrm{Res}_C(x)|\le|x|$
-- statement:
--   For the colour code on a connected three-coloured triangulation $T^\triangle$ of a closed orientable surface of genus $\ge1$, every colour $C$ and every X error $x\in\mathbb F_2^n$, the $C$-restriction $\mathrm{Res}_C(x)=\sum_vx_ve_C(v)\in C_1(R_C;\mathbb F_2)$ has at most $|x|$ edges: $|\mathrm{Res}_C(x)|\le|x|$.
--
--   Differences from the source:
--   - generalization: semi-hyperbolic colour codes $8.8.8$-$|F^\triangle|$-$L$ (Section S10 B heading) → every colour code on a connected three-coloured triangulation of a closed orientable surface of genus $\ge1$; reason: reading R7: the argument uses only the colour-code structure; every semi-hyperbolic colour code is such a triangulation
--   - encoding: the trivalent three-face-colourable tiling $T$ and the Z logical matrix $L$ → the dual triangulation $T^\triangle$; "$Lx\neq0$" as "$x$ is not a sum of X stabilizers"; reason: the same codes; for $Hx=0$ the two conditions agree for every Z logical matrix
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Eq. (S61) (Section S10 B), SI p. 78 (PDF 97)

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ModularHypQEC

/-- **Eq. (S61)** (Section S10 B), arXiv:2610.03682v1, SI p. 78 (PDF 97).

For the colour code on a connected three-coloured triangulation of a closed orientable surface
of genus `≥ 1`, every colour `C` and every X error `x ∈ 𝔽₂ⁿ`, the `C`-restriction has weight at
most `|x|`: `|Res_C(x)| ≤ |x|`. -/
theorem eq_S61 (T : ColourTriangulation) (hT : T.IsColourCodeSurface) (C : Fin 3) (x : T.F → ZMod 2) :
    (T.restricted C).chainWeight (T.res C x) ≤ T.hw x := by sorry

end ModularHypQEC
