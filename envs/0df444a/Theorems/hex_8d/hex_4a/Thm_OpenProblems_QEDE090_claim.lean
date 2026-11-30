-- Prove2me | Theorems.hex_8d.hex_4a.Thm_OpenProblems_QEDE090_claim
-- name    : OpenProblems.QEDE090.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:52:54.396566+00:00
-- url     : https://prove2.me/theorems/8d4a5f84-51f4-4c5a-b06d-1a0a559a2519
-- title:
--   Three identical vortices on a square torus are chaotic
-- statement:
--   Let $\mathbb T=\mathbb C/(\mathbb Z+i\mathbb Z)$ and $G$ the Green function of the torus Laplacian ($\Delta G=\delta_0-1$, unique up to an additive constant, which does not affect the dynamics). Three unit vortices $z_1,z_2,z_3\in\mathbb T$ evolve by the Hamiltonian flow of $H=-\sum_{j<k}G(z_j-z_k)$ for the symplectic form $\sum_k dx_k\wedge dy_k$ on the collision-free set $\{z_j\ne z_k\}$. By translation invariance the flow descends to the reduced space $M_3=\{z_j\ne z_k\}/\mathbb T$ (diagonal translations; equivalently the relative positions $w_1=z_2-z_1$, $w_2=z_3-z_1$ with $w_1,w_2,w_1-w_2\ne0$), a 4-manifold with the reduced symplectic structure, on which $H$ is a function. Claim: there is no real-analytic $F:M_3\to\mathbb R$, constant along the reduced flow, with $dF\wedge dH\not\equiv0$. (Four vortices: the same statement on the 6-dimensional reduced space, asking for no two additional independent commuting integrals, is a separate proposition ClaimN4, not part of Claim.)
-- source:
--   QED open problem QED-E090, https://floration.github.io/QED/#QED-E090

import Mathlib
import Definitions.hex_0d.hex_7c.Def_QED_E090

namespace OpenProblems.QEDE090
theorem claim : Claim := by sorry
end OpenProblems.QEDE090
