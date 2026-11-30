-- Prove2me | Theorems.hex_51.hex_ba.Thm_OpenProblems_QEDE007_claim
-- name    : OpenProblems.QEDE007.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T10:56:20.339929+00:00
-- url     : https://prove2.me/theorems/51ba04d8-5286-4450-a219-ec001c7a5487
-- title:
--   Frozen vortices for Kuramoto on a cube
-- statement:
--   Let $Q_n$ be the vertex–edge graph of the $n\times n$ subdivided surface of the cube, and $\dot\theta_i=\sum_{j\sim i}\sin(\theta_j-\theta_i)$. Prove that for every odd $n\ge3$ there is an equilibrium $\theta^*$ with the cube's 4-fold rotational symmetry about the vertical axis and winding number $\pm1$ around the central plaquettes of the top and bottom faces, whose Jacobian (the Laplacian with edge weights $\cos(\theta^*_j-\theta^*_i)$) has kernel exactly $\mathrm{span}(\mathbf 1)$ and is otherwise positive. (More generally: for which $n$ does $Q_n$ have a stable non-synchronous equilibrium?)
-- source:
--   QED open problem QED-E007, https://floration.github.io/QED/#QED-E007

import Mathlib
import Definitions.hex_4d.hex_d1.Def_QED_E007

namespace OpenProblems.QEDE007
theorem claim : Claim := by sorry
end OpenProblems.QEDE007
