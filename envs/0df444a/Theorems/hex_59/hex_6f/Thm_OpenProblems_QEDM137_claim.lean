-- Prove2me | Theorems.hex_59.hex_6f.Thm_OpenProblems_QEDM137_claim
-- name    : OpenProblems.QEDM137.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:24.991653+00:00
-- url     : https://prove2.me/theorems/596f35fe-b376-47f3-af14-95f97adab340
-- title:
--   Navier–Stokes blow-up with the force kept away from the singularity
-- statement:
--   Let $\nu>0$. Decide whether there exist $f\in C_c^\infty(\mathbb R^3\times(0,\infty);\mathbb R^3)$, $T>0$ and $x_*\in\mathbb R^3$ with $\operatorname{supp}f\cap\big(B(x_*,1)\times(0,\infty)\big)=\emptyset$ such that the unique smooth solution of $\partial_tu+(u\cdot\nabla)u+\nabla p=\nu\Delta u+f$, $\nabla\cdot u=0$, $u(\cdot,0)=0$ on $\mathbb R^3\times[0,T)$ satisfies $\sup_{t<T}\|u(t)\|_{L^2}<\infty$ and $\limsup_{t\uparrow T}\|u(t)\|_{L^\infty(B(x_*,r))}=\infty$ for every $r>0$. (By the scaling $u_\lambda(x,t)=\lambda u(\lambda x,\lambda^2t)$, the radius $1$ can be replaced by any $\rho>0$.)
-- source:
--   QED open problem QED-M137, https://floration.github.io/QED/#QED-M137

import Mathlib
import Definitions.hex_f2.hex_70.Def_QED_M137

namespace OpenProblems.QEDM137
theorem claim : Claim := by sorry
end OpenProblems.QEDM137
