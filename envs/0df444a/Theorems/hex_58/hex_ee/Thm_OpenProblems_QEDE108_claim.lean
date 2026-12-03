-- Prove2me | Theorems.hex_58.hex_ee.Thm_OpenProblems_QEDE108_claim
-- name    : OpenProblems.QEDE108.claim
-- status  : Disproved
-- author  : @floration
-- created : 2026-11-28T10:51:22.56402+00:00
-- url     : https://prove2.me/theorems/58eefe9e-0b4e-5afe-9307-5a8cf9166d87
-- title:
--   KdV with a cosine coefficient
-- statement:
--   Consider $u_t+u_{xxx}+(\cos(x)\,u^3)_x=0$ on $\mathbb T=\mathbb R/2\pi\mathbb Z$ with real $u_0\in C^\infty(\mathbb T)$. It is Hamiltonian, $u_t=\partial_x\frac{\delta H}{\delta u}$ with $H=\int(\tfrac12u_x^2-\tfrac14\cos(x)u^4)$, and conserves $\int u$ and $H$. However, $\frac{d}{dt}\int u^2=\frac12\int\sin(x)u^4$. Decide whether every such $u_0$ yields a global smooth solution, or whether $\|u(t)\|_{H^1}\to\infty$ in finite time for some $u_0$.
-- source:
--   QED open problem QED-E108, https://floration.github.io/QED/#QED-E108

import Mathlib
import Definitions.hex_32.hex_b2.Def_QED_E108

namespace OpenProblems.QEDE108
theorem claim : Claim := by sorry
end OpenProblems.QEDE108
