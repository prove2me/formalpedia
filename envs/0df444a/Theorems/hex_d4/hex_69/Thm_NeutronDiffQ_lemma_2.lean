-- Prove2me | Theorems.hex_d4.hex_69.Thm_NeutronDiffQ_lemma_2
-- name    : NeutronDiffQ.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:57.661635+00:00
-- url     : https://prove2.me/theorems/d469c0dd-640e-5046-868b-dd27c8cd6c63
-- title:
--   Lemma 2 — 1D Laplacian: $\lambda_{\min}=\Theta(h)$, $\lambda_{\max}=\Theta(1/h)$, $\kappa=\Theta(h^{-2})$
-- statement:
--   Let $h=1/n$ and let $P^{(1)}$ be the 1D finite element Laplacian $P^{(1)}_{ii'}=\int_0^1\varphi_i'\varphi_{i'}'\,dx$ (Definition 6). As $h\to0$,
--   $$\lambda_{\min}(P^{(1)})=\Theta(h),\qquad \lambda_{\max}(P^{(1)})=\Theta(1/h),\qquad \kappa(P^{(1)})=\Theta\big((1/h)^2\big),$$
--   with both the lower and the upper bound in each $\Theta$.
--
--   Together with Lemma 1 this gives the spectra of the 3D matrices through Kronecker products.
--
--   Differences from the source: none.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 2, p. 11

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 2** (arXiv:2604.05098v2, p. 11). The minimum and maximum eigenvalues of the 1D
Laplacian `P^(1)` are `Θ(h)` and `Θ(1/h)`, and its condition number is `Θ((1/h)²)`, as
`h = 1/n → 0`. -/
theorem lemma_2 :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ≤ eigMin (lapMat 1 n) ∧ eigMin (lapMat 1 n) ≤ C * (1 / (n : ℝ))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ≤ eigMax (lapMat 1 n) ∧ eigMax (lapMat 1 n) ≤ C * (n : ℝ)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ^ 2 ≤ condNum (lapMat 1 n) ∧ condNum (lapMat 1 n) ≤ C * (n : ℝ) ^ 2) := by sorry

end NeutronDiffQ
