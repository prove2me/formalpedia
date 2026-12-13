-- Prove2me | Theorems.hex_a3.hex_a2.Thm_NeutronDiffQ_lemma_3
-- name    : NeutronDiffQ.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:52.781479+00:00
-- url     : https://prove2.me/theorems/a3a2ac3e-9433-522f-9f1c-7d7f5401f0c7
-- title:
--   Lemma 3 — extreme eigenvalues of the 3D mass matrix are $\Theta(h^3)$
-- statement:
--   Let $h=1/n$ and let $M^{(3)}$ be the 3D finite element mass matrix $M^{(3)}_{\mathbf m\mathbf m'}=\int_{[0,1]^3}\varphi_{\mathbf m}\varphi_{\mathbf m'}\,dx$ (Definition 5). As $h\to0$,
--   $$\lambda_{\min}(M^{(3)})=\Theta(h^3),\qquad \lambda_{\max}(M^{(3)})=\Theta(h^3),\qquad \kappa(M^{(3)})=\Theta(1).$$
--
--   This is used for the absorption matrix (Theorem 3) and the fission matrix (Theorem 4).
--
--   Differences from the source: none.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 3, p. 11

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 3** (arXiv:2604.05098v2, p. 11). The minimum and maximum eigenvalues of the 3D mass
matrix `M^(3)` are both `Θ(h³)`, and its condition number is `Θ(1)`, as `h = 1/n → 0`. -/
theorem lemma_3 :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ^ 3 ≤ eigMin (massMat 3 n) ∧
        eigMin (massMat 3 n) ≤ C * (1 / (n : ℝ)) ^ 3) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ^ 3 ≤ eigMax (massMat 3 n) ∧
        eigMax (massMat 3 n) ≤ C * (1 / (n : ℝ)) ^ 3) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c ≤ condNum (massMat 3 n) ∧ condNum (massMat 3 n) ≤ C) := by sorry

end NeutronDiffQ
