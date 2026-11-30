-- Prove2me | Theorems.hex_60.hex_2b.Thm_EthierKurtz_simplexDiffusionOperator_nonpos_of_isMax
-- name    : EthierKurtz.simplexDiffusionOperator_nonpos_of_isMax
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:09:41.711364+00:00
-- url     : https://prove2.me/theorems/602be65f-216e-40b3-a0bd-61fefcff5f0c
-- title:
--   Positive maximum principle for the simplex diffusion operator
-- statement:
--   Let $d\ge 0$ and let $K_d=\{x\in\mathbb R^d: x_i\ge 0,\ \sum_i x_i\le 1\}$ be the simplex. Let $b:K_d\to\mathbb R^d$ be any drift satisfying the inward boundary inequalities
--   $$b_i(x)\ge 0 \text{ whenever } x_i=0,\qquad \sum_i b_i(x)\le 0 \text{ whenever } \sum_i x_i=1 .$$
--   Let $f:\mathbb R^d\to\mathbb R$ be twice continuously differentiable and suppose that the restriction of $f$ to $K_d$ attains its maximum at a point $x\in K_d$. Then the simplex diffusion operator satisfies
--   $$Gf(x)=\frac12\sum_{i,j}x_i(\delta_{ij}-x_j)\,\partial_i\partial_j f(x)+\sum_i b_i(x)\,\partial_i f(x)\le 0 .$$
--
--   This is the positive maximum principle for the operator $G$ of Ethier and Kurtz, Chapter 8, equation (1.15), on its $C^2(K_d)$ domain. It is the hypothesis (b) of the generation criterion Chapter 4, Theorem 2.2, used in the proof of Chapter 8, Theorem 2.8, and it also yields dissipativity of $G$ in the supremum norm. No continuity or Lipschitz property of $b$ is needed.
--
--   **Formalization Note** The second-order term uses the iterated Fréchet derivative evaluated on coordinate vectors, exactly as in `simplexDiffusionOperator`.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (1986), Ch. 8, eq. (1.15) p. 368 and proof of Theorem 2.8 p. 375; positive maximum principle as in Ch. 4, Theorem 2.2, p. 165.

import Definitions.hex_42.hex_bb.Def_EthierKurtz_WFState
import Definitions.hex_2d.hex_22.Def_EthierKurtz_simplexDiffusionOperator

open Filter
open scoped Topology BigOperators ContDiff NNReal
namespace EthierKurtz

/-- Positive maximum principle for the simplex diffusion operator: at a point of
`K_d` where a `C²` function attains its maximum over `K_d`, the operator is `≤ 0`,
for any drift satisfying the inward boundary inequalities. -/
theorem simplexDiffusionOperator_nonpos_of_isMax {d : ℕ} (b : WFState d → Fin d → ℝ)
    (hfaces : ∀ x : WFState d, ∀ i : Fin d, x.val i = 0 → 0 ≤ b x i)
    (htop : ∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, b x i) ≤ 0)
    (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : WFState d)
    (hmax : ∀ y : WFState d, f y.val ≤ f x.val) :
    simplexDiffusionOperator b f x ≤ 0 := by sorry
