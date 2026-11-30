-- Prove2me | Theorems.hex_77.hex_96.Thm_OpenProblems_QEDE193_claim
-- name    : OpenProblems.QEDE193.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:58:43.408069+00:00
-- url     : https://prove2.me/theorems/77965b6b-beab-454f-9ff7-b8035ffc4cea
-- title:
--   Do hexagonal and cubic ice have the same residual entropy?
-- statement:
--   Let $D$ be the diamond net and $H$ the lonsdaleite net (4-regular, period lattices $\Lambda_D,\Lambda_H\cong\mathbb Z^3$). For $m\ge1$ let $D_m=D/m\Lambda_D$ and $H_m=H/m\Lambda_H$ (finite 4-regular toroidal quotients, treated as multigraphs; parallel edges occur only for $m=1$). For a 4-regular multigraph $G$ let $\mathrm{EO}(G)$ be the number of orientations of $G$ with in-degree $2$ at every vertex. Prove or disprove: the limits $W_c=\lim_m|\mathrm{EO}(D_m)|^{1/|V(D_m)|}$ and $W_h=\lim_m|\mathrm{EO}(H_m)|^{1/|V(H_m)|}$ both exist and are equal. (Existence of both limits is standard, and $W_h\ge W_c$ by Onsager/Nagle, so the disproof direction amounts to $W_h>W_c$.)
-- source:
--   QED open problem QED-E193, https://floration.github.io/QED/#QED-E193

import Mathlib
import Definitions.hex_9d.hex_63.Def_QED_E193

namespace OpenProblems.QEDE193
theorem claim : Claim := by sorry
end OpenProblems.QEDE193
