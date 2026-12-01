-- Prove2me | Theorems.hex_64.hex_62.Thm_ChanceStateCtrl_PDE_isDirichletSol_unique
-- name    : ChanceStateCtrl.PDE.isDirichletSol_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:02:53.286858+00:00
-- url     : https://prove2.me/theorems/64628326-0de0-5b15-b9e0-77b598cda644
-- title:
--   Lemma 1.2 / 3.6 (uniqueness) — weak Dirichlet solutions in $H^1_0(D)\cap\mathcal C(\bar D)$ are unique
-- statement:
--   Let $D\subseteq\mathbb R^d$ with $d\ge1$ be open and bounded, and let $F:D\to\mathbb R$. If $y_1$ and $y_2$ are both weak solutions in $H^1_0(D)\cap\mathcal C(\bar D)$ of the Dirichlet problem
--   $$-\Delta y=F\ \text{ in }D,\qquad y=0\ \text{ on }\partial D,$$
--   that is, each $y_k$ is continuous on $\bar D$, vanishes on $\partial D$, lies in $L^2(D)$ with weak first derivatives in $L^2(D)$, and satisfies
--   $$\int_D\nabla y_k\cdot\nabla\varphi\,dx=\int_D F\varphi\,dx\qquad\text{for all }\varphi\in C_c^\infty(D),$$
--   then
--   $$y_1(x)=y_2(x)\qquad\text{for all }x\in\bar D.$$
--
--   This is the uniqueness part of Lemma 1.2 (and of Lemma 3.6, applied for each fixed $\omega$) of Geiersbach and Henrion: the state of the control problem is uniquely determined by the control and the source. It is what identifies an arbitrary weak solution with the value of the solution operator $A^{-1}$, and is the only consequence of Lemma 3.6 used in the sufficiency direction of Theorem 3.10. The statement holds for every dimension $d\ge1$ and every bounded open $D$; the class-S condition and $d\le3$ are needed only for existence and continuity of solutions.
--
--   **Formalization Note** Weak solutions are `ChanceStateCtrl.PDE.IsDirichletSol D F y`, the class $H^1_0(D)\cap\mathcal C(\bar D)$ of the mission's setting.
-- source:
--   Geiersbach & Henrion, Optimality conditions in control problems with random state constraints in probabilistic or almost-sure form, arXiv:2306.03965v2, https://arxiv.org/abs/2306.03965, p. 3, Lemma 1.2 (uniqueness of the solution ŷ(·, z) ∈ H¹₀(D) ∩ C(D̄) of (2)) and p. 20, Lemma 3.6 (uniqueness of y(·, ω))

import Mathlib
import Definitions.hex_27.hex_ca.Def_ChanceStateCtrl_PDE_Model

open MeasureTheory

namespace ChanceStateCtrl.PDE

/-- Uniqueness part of Lemma 1.2 (p. 3): two weak solutions in `H¹₀(D) ∩ C(D̄)` of
`−Δy = F` in `D`, `y = 0` on `∂D`, agree on `D̄`. -/
theorem isDirichletSol_unique {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {F y₁ y₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : ChanceStateCtrl.PDE.IsDirichletSol D F y₁) (h₂ : ChanceStateCtrl.PDE.IsDirichletSol D F y₂) :
    ∀ x ∈ closure D, y₁ x = y₂ x := by sorry

end ChanceStateCtrl.PDE
