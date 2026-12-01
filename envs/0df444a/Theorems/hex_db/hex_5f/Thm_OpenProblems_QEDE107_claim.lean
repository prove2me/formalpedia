-- Prove2me | Theorems.hex_db.hex_5f.Thm_OpenProblems_QEDE107_claim
-- name    : OpenProblems.QEDE107.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T10:51:38.158597+00:00
-- url     : https://prove2.me/theorems/db5f2e11-85e7-48fb-b534-3725e391e704
-- title:
--   A Jörgens theorem for the Hessian permanent
-- statement:
--   Let $u\in C^4(\mathbb R^2)$ satisfy $u_{xx}u_{yy}+u_{xy}^2=1$, $u_{xx}>0$ and $2u_{xy}^2<1$ on $\mathbb R^2$ (these are exactly the conditions for the linearized operator $u_{yy}\partial_{xx}+2u_{xy}\partial_{xy}+u_{xx}\partial_{yy}$ to be elliptic; they force $u$ convex with $0<\det D^2u=1-2u_{xy}^2\le1$). Prove or disprove that $u$ is a quadratic polynomial.
-- source:
--   QED open problem QED-E107, https://floration.github.io/QED/#QED-E107

import Mathlib
import Definitions.hex_c0.hex_e3.Def_QED_E107

namespace OpenProblems.QEDE107
theorem claim : Claim := by sorry
end OpenProblems.QEDE107
