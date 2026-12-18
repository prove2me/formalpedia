-- Prove2me | Theorems.hex_49.hex_48.Thm_GradDynFPA_vgrad_gS
-- name    : GradDynFPA.vgrad_gS
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:37:34.932776+00:00
-- url     : https://prove2.me/theorems/494847bc-1d5b-55da-bf05-86f88d180af3
-- title:
--   Gradient of the cubic potential $g^{S,c}(x)=h^S(x)(1-c^\top x)$
-- statement:
--   Let $\alpha$ be a finite set, $S\subseteq\alpha$, $k=|\alpha\setminus S|$ and $c\in\mathbb R^\alpha$. Let $h^S$ be the quadratic potential (7) and $g^{S,c}$ the cubic potential:
--
--   $$h^S(x)=-\frac{1}{2k}\Big(1-\sum_{b\notin S}x(b)\Big)^2-\frac12\sum_{b\in S}x(b)^2,\qquad g^{S,c}(x)=h^S(x)\,\big(1-c^\top x\big).$$
--
--   Then $g^{S,c}$ is differentiable at every $x\in\mathbb R^\alpha$, and its partial derivatives are
--
--   $$\frac{\partial g^{S,c}}{\partial x(a)}(x)=\big(1-c^\top x\big)\,\frac{\partial h^S}{\partial x(a)}(x)-h^S(x)\,c(a),$$
--
--   where
--
--   $$\frac{\partial h^S}{\partial x(a)}(x)=\begin{cases}-x(a), & a\in S,\\[2pt] \dfrac{1-\sum_{b\notin S}x(b)}{k}, & a\notin S.\end{cases}$$
--
--   This explicit gradient is what every computation with the potentials uses: their tangentiality (Theorem 4.1, Observation 1, Proposition 4.3), their rates of change (equations (10) and (15)), and the eliminations of Section 5. Taking $c=0$ gives the gradient of $h^S$ itself.
--
--   **Formalization Note.** Lean's division gives $1/0=0$, so the formula also holds, trivially, when $S=\alpha$.
-- source:
--   Ahunbay, Zheng and Lin, arXiv:2606.05108v1, equation (7) (p. 11) and the derivation of the gradient of g^{S,c} in Section 4 (pp. 17-18).

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS

namespace GradDynFPA

open Finset

theorem vgrad_gS {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (c : α → ℝ)
    (x : α → ℝ) :
    DifferentiableAt ℝ (gS S c) x ∧
    ∀ a, vgrad (gS S c) x a =
      (1 - ∑ b, c b * x b) *
          (if a ∈ S then -x a else (1 - ∑ b ∈ univ \ S, x b) / ((univ \ S).card : ℝ)) -
        hS S x * c a := by sorry
end GradDynFPA
