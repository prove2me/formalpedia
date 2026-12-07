-- Prove2me | Theorems.hex_ca.hex_13.Thm_NeutronDiffQ_theorem_6
-- name    : NeutronDiffQ.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:25.847001+00:00
-- url     : https://prove2.me/theorems/ca1383c0-d2ce-5174-9731-6d5c3a9b43ef
-- title:
--   Theorem 6 — convergence of the eigenvalue: $|\lambda_{\min}-\lambda_h|=O(h^{\gamma/\pi})$ and $|k_{\max}-k_h|=O(h^{\gamma/\pi})$
-- statement:
--   Consider the neutron diffusion problem with piecewise-constant data $D$, $\Sigma_a>0$, $\nu\Sigma_f\ge0$ on $\Omega=[0,1]^3$ (Problem 1). Let $\lambda_{\min}$ be the smallest eigenvalue of the weak problem (Problem 2) and $k_{\max}=1/\lambda_{\min}$. Let $\lambda_h$ be eigenvalues of the discrete generalized eigenproblem $(L+A)u=\lambda_hCu$ (Problem 4) with mesh size $h=1/n$, converging to $\lambda_{\min}$ as $h\to0$, and $k_h=1/\lambda_h$. Then
--   $$|\lambda_{\min}-\lambda_h|=O\big(h^{\gamma/\pi}\big)\qquad\text{and}\qquad |k_{\max}-k_h|=O\big(h^{\gamma/\pi}\big),\qquad \gamma=\sqrt{D_{\min}/D_{\max}}.$$
--   The constant may depend on the data and on the chosen sequence $\lambda_h$, but not on $h$.
--
--   This is the accuracy guarantee of the uniform finite element method: to reach eigenvalue error $\epsilon$ it suffices to take $h$ of order $\epsilon^{\pi/\gamma}$.
--
--   Differences from the source:
--   - generalization: h → 0 through admissible meshes (Section III.B standing assumption) → h = 1/n with n in an arbitrary set S of mesh numbers (admissible or not), eigenvalues λ_h required for all large n ∈ S; reason: S = the admissible meshes gives the paper's statement; the discretization and the Babuska-Osborn theory need no admissibility
--   - reading: Problem 4: "there exists u_h ∈ ℝ^N such that (L + A)u_h = λ_h C u_h" → u_h ≠ 0; reason: with u_h = 0 every λ would be an eigenvalue; eigenvectors are nonzero
--   - reading: Problem 2: (λ, ϕ) is an eigenpair if ϕ ∈ H¹₀(Ω) and a(ϕ, ψ) = λ b(ϕ, ψ) for all ψ ∈ H¹₀(Ω) → ϕ ∈ H¹₀(Ω), ϕ not a.e. zero on Ω, and the same identity (IsWeakEigenpair); reason: with ϕ = 0 every λ would satisfy (11) and λmin would not exist; Problem 1 asks for a nonzero ϕ
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Theorem 6, p. 18

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open Filter Topology

namespace NeutronDiffQ

/-- **Theorem 6** (arXiv:2604.05098v2, p. 18; convergence of eigenvalue). Let `λmin` be the
smallest eigenvalue of the weak Problem 2 and let `λ_h` be eigenvalues of the discrete Problem 4
(`h = 1/n`, `n` ranging over any set `S` of mesh numbers, e.g. the admissible ones) converging
to `λmin`. Then `|λmin − λ_h| = O(h^{γ/π})` and `|kmax − k_h| = O(h^{γ/π})`, where
`γ = √(Dmin/Dmax)`, `kmax = 1/λmin` and `k_h = 1/λ_h`. -/
theorem theorem_6 (data : NeutronData) (lamMin : ℝ) (hmin : IsLeast (weakEigenvalues data) lamMin)
    (S : Set ℕ) (lamH : ℕ → ℝ)
    (hsel : ∀ᶠ n in atTop ⊓ 𝓟 S, lamH n ∈ discreteEigenvalues data n)
    (hconv : Tendsto lamH (atTop ⊓ 𝓟 S) (𝓝 lamMin)) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ∈ S, N ≤ n →
      |lamMin - lamH n| ≤ C * (1 / (n : ℝ)) ^ (data.gamma / Real.pi) ∧
      |1 / lamMin - 1 / lamH n| ≤ C * (1 / (n : ℝ)) ^ (data.gamma / Real.pi) := by sorry

end NeutronDiffQ
