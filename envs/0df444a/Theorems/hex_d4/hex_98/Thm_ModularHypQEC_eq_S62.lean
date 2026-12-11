-- Prove2me | Theorems.hex_d4.hex_98.Thm_ModularHypQEC_eq_S62
-- name    : ModularHypQEC.eq_S62
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:42.146968+00:00
-- url     : https://prove2.me/theorems/d4988e0f-db86-5045-bb68-67317d5718b0
-- title:
--   Eq. (S62) (Section S10 B) — $h_R+h_G+h_B=0$ in $H_1(\Sigma_g;\mathbb F_2)$
-- statement:
--   For the colour code on a connected three-coloured triangulation $T^\triangle$ of a closed orientable surface $\Sigma_g$ of genus $g\ge1$ and every X error $x$, the sum $\mathrm{Res}_R(x)+\mathrm{Res}_G(x)+\mathrm{Res}_B(x)$ of the three restrictions, as a 1-chain of $T^\triangle$, is a boundary. For $Hx=0$ the restrictions are cycles with classes $h_C=[\mathrm{Res}_C(x)]\in H_1(\Sigma_g;\mathbb F_2)$, and this says $h_R+h_G+h_B=0$.
--
--   Differences from the source:
--   - generalization: "for any error $x$, the sum of the three homology classes is trivial", where $h_C=[\mathrm{Res}_C(x)]$ exists only when $\mathrm{Res}_C(x)$ is a cycle → for every $x$, the sum of the three chains is a boundary of $T^\triangle$; reason: for $Hx=0$ (cycles) this is exactly $h_R+h_G+h_B=0$; for other $x$ it is the chain-level statement the paper's argument gives ("the sum of the three C-restrictions of a single qubit error on qubit $v$ is the boundary of the corresponding triangle $\tau_v$")
--   - reading: classes in $H_1(\Sigma_g;\mathbb F_2)$ of cycles of three different restricted lattices → the sum of the three chains, viewed in $C_1(T^\triangle)$, is a boundary of $T^\triangle$; reason: the restricted lattices cellulate the same surface and their edges are edges of $T^\triangle$; this is the paper's identification ("the boundary of the corresponding triangle $\tau_v$")
--   - generalization: semi-hyperbolic colour codes $8.8.8$-$|F^\triangle|$-$L$ (Section S10 B heading) → every colour code on a connected three-coloured triangulation of a closed orientable surface of genus $\ge1$; reason: reading R7: the argument uses only the colour-code structure; every semi-hyperbolic colour code is such a triangulation
--   - encoding: the trivalent three-face-colourable tiling $T$ → the dual triangulation $T^\triangle$; reason: the same codes
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Eq. (S62) (Section S10 B), SI p. 79 (PDF 98)

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ModularHypQEC

/-- **Eq. (S62)** (Section S10 B), arXiv:2610.03682v1, SI p. 79 (PDF 98).

For the colour code on a connected three-coloured triangulation of a closed orientable surface
of genus `≥ 1` and every X error `x`, the sum of the three `C`-restrictions
`Res_R(x) + Res_G(x) + Res_B(x)`, as a 1-chain of `T△`, is a boundary. When `Hx = 0` the three
restrictions are cycles with homology classes `h_C = [Res_C(x)] ∈ H₁(Σ_g; 𝔽₂)`, and this says
`h_R + h_G + h_B = 0`. -/
theorem eq_S62 (T : ColourTriangulation) (hT : T.IsColourCodeSurface) (x : T.F → ZMod 2) :
    T.complex.IsBoundary (fun e => ∑ C : Fin 3, T.incl C (T.res C x) e) := by sorry

end ModularHypQEC
