-- Prove2me | Theorems.hex_49.hex_cd.Thm_OpenProblems_QEDE003_keller_trinomial_construction
-- name    : OpenProblems.QEDE003.keller_trinomial_construction
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-29T00:38:44.110754+00:00
-- url     : https://prove2.me/theorems/49cdf734-c7c1-5452-90f5-a751f1844fe7
-- title:
--   QED-E003: Keller maps with trinomial quotient cover
-- statement:
--   Let $n\ge3$. There is a polynomial map $F:\mathbb{C}^3\to\mathbb{C}^3$ with constant nonzero Jacobian determinant whose quotient cover is the generic trinomial
--
--   $$X^n - PX + Q$$
--
--   over $\mathbb{C}(P,Q)$. More precisely, the base field $L=\mathbb{C}(F_1,F_2,F_3)$ is generated over $\mathbb{C}$ by algebraically independent elements $P,Q$ and one element $T$ transcendental over $\mathbb{C}(P,Q)$; the source field $K=\mathbb{C}(x_1,x_2,x_3)$ has a primitive element $\alpha$ over $L$ with
--
--   $$\operatorname{minpoly}_L(\alpha)=X^n-PX+Q,$$
--
--   and $[K:L]=n$.
--
--   The construction is the weighted one-variable lift. Choose $\lambda$ satisfying $(1+\lambda)^n-\lambda^n-n\lambda^{n-1}=0$, set $p(w)=n(w+\lambda)^{n-1}-n\lambda^{n-1}$ and $c=-p(1)$, and let $q$ be the integral of $wp^{\prime}(w)/c$ with $q(0)=0$. The resulting map has determinant $c$ and inverse equation $w^n-w^2=wP-cQ$; after the translation $W=w+\lambda$ this becomes the displayed trinomial. This child isolates the explicit construction and its degree computation from the monodromy computation.
-- source:
--   General one-variable construction in algal/jacobianfun, RESEARCH.md, Sections 3 and 5 (https://raw.githubusercontent.com/algal/jacobianfun/main/RESEARCH.md); QED-E003, https://floration.github.io/QED/#QED-E003.

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003
import Definitions.hex_7c.hex_db.Def_QED_E003_TrinomialModel

namespace OpenProblems.QEDE003
theorem keller_trinomial_construction (n : ℕ) (hn : 3 ≤ n) :
    ∃ (F : Fin 3 → Poly3) (α : K3),
      IsKeller F ∧ HasTrinomialModelWith F n α := by sorry
end OpenProblems.QEDE003
