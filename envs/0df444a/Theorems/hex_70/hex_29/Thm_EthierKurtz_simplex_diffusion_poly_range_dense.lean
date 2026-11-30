-- Prove2me | Theorems.hex_70.hex_29.Thm_EthierKurtz_simplex_diffusion_poly_range_dense
-- name    : EthierKurtz.simplex_diffusion_poly_range_dense
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:21:08.622661+00:00
-- url     : https://prove2.me/theorems/70293f88-e2df-4a5a-9258-218103f9bd32
-- title:
--   Dense range of $I-G$ on polynomials for the simplex diffusion
-- statement:
--   Let $d\ge1$ and $K_d=\{x\in\mathbb R^d: x_i\ge0,\ \sum_i x_i\le1\}$. Let $b:K_d\to\mathbb R^d$ be globally Lipschitz and satisfy the inward boundary inequalities
--   $$b_i(x)\ge0 \text{ whenever } x_i=0,\qquad \sum_i b_i(x)\le0 \text{ whenever } \sum_i x_i=1,$$
--   and let
--   $$Gf(x)=\frac12\sum_{i,j}x_i(\delta_{ij}-x_j)\,\partial_i\partial_j f(x)+\sum_i b_i(x)\,\partial_i f(x).$$
--   Then the set
--   $$\{\,f-Gf \;:\; f \text{ is (the restriction to } K_d \text{ of) a real polynomial in } x_1,\dots,x_d\,\}$$
--   is dense in $C(K_d)$ for the supremum norm.
--
--   This is the range condition (with $\lambda=1$) in the generation criterion of Ethier and Kurtz, Chapter 4, Theorem 2.2, for the operator $G$ restricted to polynomials. Together with the positive maximum principle it yields Chapter 8, Theorem 2.8: the closure of $G$ generates a Feller semigroup on $C(K_d)$, and polynomials form a core.
--
--   **Formalization Note** $C(K_d)$ is represented by bounded continuous functions on `WFState d`; a pair $(f,Gf)$ is taken from `simplexDiffusionGraph b`, whose first coordinate is required to agree on $K_d$ with the evaluation of a multivariate polynomial.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (1986), Ch. 8, Theorem 2.8, p. 375 (range condition in its proof, via Ch. 4, Theorem 2.2, p. 165, and Ch. 1, Proposition 3.1 / core conventions p. 17).

import Definitions.hex_42.hex_bb.Def_EthierKurtz_WFState
import Definitions.hex_82.hex_09.Def_EthierKurtz_simplexDiffusionGraph

open Filter
open scoped Topology BigOperators ContDiff NNReal
namespace EthierKurtz

/-- Range condition with the polynomial core: for a Lipschitz inward drift, the
functions `f - Gf` with `f` a polynomial restricted to `K_d` are uniformly dense
in `C(K_d)`. -/
theorem simplex_diffusion_poly_range_dense (d : ℕ) (hd : 0 < d)
    (b : WFState d → Fin d → ℝ)
    (hLipschitz : ∃ L : ℝ≥0, LipschitzWith L b)
    (hfaces : ∀ x : WFState d, ∀ i : Fin d, x.val i = 0 → 0 ≤ b x i)
    (htop : ∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, b x i) ≤ 0) :
    Dense ((fun fg : BoundedContinuousFunction (WFState d) ℝ ×
        BoundedContinuousFunction (WFState d) ℝ => fg.1 - fg.2) ''
      {fg | fg ∈ simplexDiffusionGraph b ∧ ∃ p : MvPolynomial (Fin d) ℝ,
        ∀ x : WFState d, fg.1 x = MvPolynomial.eval x.val p}) := by sorry
