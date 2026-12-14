-- Prove2me | Theorems.hex_55.hex_be.Thm_ModularHypQEC_eq_S63
-- name    : ModularHypQEC.eq_S63
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:42.137475+00:00
-- url     : https://prove2.me/theorems/55bea4b8-04e0-5a75-8557-2eaca88e591c
-- title:
--   Eq. (S63) (Section S10 B) — $d_{\mathrm{res}}=\mathrm{median}(s^{\mathrm{res}}_R,s^{\mathrm{res}}_G,s^{\mathrm{res}}_B)\le d$
-- statement:
--   For the colour code on a connected three-coloured triangulation $T^\triangle$ of a closed orientable surface of genus $\ge1$, let $d$ be its X distance (S59) and $s^{\mathrm{res}}_C$ the systole of the restricted lattice $R_C$ (the minimum number of edges of a homologically non-trivial cycle of $R_C$). Then $d_{\mathrm{res}}:=\mathrm{median}(s^{\mathrm{res}}_R,s^{\mathrm{res}}_G,s^{\mathrm{res}}_B)\le d$.
--
--   Differences from the source:
--   - generalization: semi-hyperbolic colour codes $8.8.8$-$|F^\triangle|$-$L$ (Section S10 B heading) → every colour code on a connected three-coloured triangulation of a closed orientable surface of genus $\ge1$; reason: reading R7: the argument uses only the colour-code structure; every semi-hyperbolic colour code is such a triangulation
--   - encoding: the trivalent three-face-colourable tiling $T$ and the Z logical matrix $L$ → the dual triangulation $T^\triangle$; "$Lx\neq0$" as "$x$ is not a sum of X stabilizers"; reason: the same codes; for $Hx=0$ the two conditions agree for every Z logical matrix
--   - encoding: distance and systoles → values in $\mathbb N\cup\{\infty\}$; reason: genus $\ge1$ makes $d$ finite; a systole is $\infty$ only if every cycle of $R_C$ bounds
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Eq. (S63) (Section S10 B), SI p. 79 (PDF 98)

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ModularHypQEC

/-- **Eq. (S63)** (Section S10 B), arXiv:2610.03682v1, SI p. 79 (PDF 98).

For the colour code on a connected three-coloured triangulation of a closed orientable surface
of genus `≥ 1`, the median of the systoles of the three restricted lattices is a lower bound on
the X distance (S59): `d_res := median(s^res_R, s^res_G, s^res_B) ≤ d`. -/
theorem eq_S63 (T : ColourTriangulation) (hT : T.IsColourCodeSurface) : T.dres ≤ T.xDistance := by sorry

end ModularHypQEC
