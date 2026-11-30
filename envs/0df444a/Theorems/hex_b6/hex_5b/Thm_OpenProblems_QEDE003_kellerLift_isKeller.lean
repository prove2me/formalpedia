-- Prove2me | Theorems.hex_b6.hex_5b.Thm_OpenProblems_QEDE003_kellerLift_isKeller
-- name    : OpenProblems.QEDE003.kellerLift_isKeller
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-29T01:28:06.953628+00:00
-- url     : https://prove2.me/theorems/b65b3c9b-5de5-5074-9350-c201e3b5f616
-- title:
--   QED-E003: the weighted lift is Keller
-- statement:
--   Let $n\ge 3$ and let $\lambda$ be a good parameter, so that $c=-p(1)\neq 0$ and $\kappa=p'(1)/c\neq -2$. Form the weighted lift
--   $$F=(\alpha/x^2,\ \beta/x,\ x\gamma),$$
--   where $v=xy$, $t=x^2z$, $u=1+v$, $\gamma=1+av+t$, $w=u\gamma$, $a=-(1+\kappa)/(2+\kappa)$, $\beta=c+p(w)/\gamma$, and $\alpha=u+q(w)/\gamma^2$ with $q'(w)=wp'(w)/c$ and $q(0)=0$.
--
--   Then $F:\mathbb{C}^3\to\mathbb{C}^3$ is a polynomial map and its Jacobian determinant is the nonzero constant $c$. Equivalently, $F$ is a Keller map. This isolates the polynomiality and Jacobian computation of the construction from the field-theoretic trinomial computation.
-- source:
--   algal/jacobianfun, RESEARCH.md, Sections 3 and 5 (https://raw.githubusercontent.com/algal/jacobianfun/main/RESEARCH.md); QED-E003, https://floration.github.io/QED/#QED-E003

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003
import Definitions.hex_7c.hex_db.Def_QED_E003_TrinomialModel
import Definitions.hex_08.hex_96.Def_QED_E003_KellerLift

namespace OpenProblems.QEDE003
theorem kellerLift_isKeller (n : ℕ) (hn : 3 ≤ n) (lam : ℂ)
    (hlam : GoodLambda n lam) :
    IsKeller (kellerLift n lam) := by sorry
end OpenProblems.QEDE003
