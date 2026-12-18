-- Prove2me | Theorems.hex_5c.hex_1e.Thm_NeutronDiffQ_lemma_29
-- name    : NeutronDiffQ.lemma_29
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:11.472087+00:00
-- url     : https://prove2.me/theorems/5c1e84ad-a931-5762-817e-2b0b8e0246b0
-- title:
--   Lemma 29 — $|\langle s|\hat v_h\rangle-\theta_h|=O(h^{1/2})$
-- statement:
--   In the setting of Theorem 14 (data of Problem 1 whose weak problem has a minimum eigenvalue $\lambda_{\min}$, admissible meshes $h=1/n$), let $s$ be the uniform superposition over the $N=(1/h-1)^3$ mesh nodes, $u_h$ any eigenvector of $(L_h+A_h)^{-1}C_h$ for its maximum eigenvalue, $\hat v_h=C_h^{1/2}u_h/\|C_h^{1/2}u_h\|$, $\phi_h=\sum_m(u_h)_m\varphi_m$, $f=\nu\Sigma_f$ and
--   $$\theta_h=\frac{\int_\Omega\sqrt f\,\phi_h}{\|\sqrt f\,\phi_h\|_{L^2(\Omega)}}.$$
--   Then
--   $$|\langle s|\hat v_h\rangle-\theta_h|=O\big(h^{1/2}\big),$$
--   with a constant depending on the data but not on $h$ or $u_h$.
--
--   This is the first step of Theorem 14: the discrete overlap is a quadrature of the continuous one.
--
--   **Formalization Note** $h=1/n$. If the region boundaries are such that no mesh is admissible, the statement holds vacuously; the paper assumes admissible meshes exist (Section III.B).
--
--   Differences from the source:
--   - reading: N = (1/h − 1)^d fine mesh nodes → d = 3; reason: Problems 1-5 are posed on [0, 1]³
--   - reading: "let s, v̂_h, θ and θ_h be as defined in Theorem 14" → the setting of Theorem 14: the minimum eigenvalue of Problem 2 exists, admissible meshes, every top eigenvector u_h; reason: the lemma is stated inside Theorem 14; the absolute value is not needed because v̂_h and θ_h change sign together with u_h
--   - reading: Problem 2: (λ, ϕ) is an eigenpair if ϕ ∈ H¹₀(Ω) and a(ϕ, ψ) = λ b(ϕ, ψ) for all ψ ∈ H¹₀(Ω) → ϕ ∈ H¹₀(Ω), ϕ not a.e. zero on Ω, and the same identity (IsWeakEigenpair); reason: with ϕ = 0 every λ would satisfy (11) and λmin would not exist; Problem 1 asks for a nonzero ϕ
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 29, p. 49

import Mathlib
import Definitions.hex_06.hex_52.Def_NeutronDiffQ_Overlap

open MeasureTheory
open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 29** (arXiv:2604.05098v2, p. 49). In the setting of Theorem 14 (minimum eigenvalue
`λmin` of Problem 2, admissible meshes `h = 1/n`), for every eigenvector `u_h` of
`(L_h + A_h)⁻¹ C_h` with maximum eigenvalue,
`|⟨s|v̂_h⟩ − θ_h| = O(h^{1/2})` (E6), where `v̂_h = C_h^{1/2} u_h / ‖C_h^{1/2} u_h‖`,
`θ_h = ∫_Ω √f ϕ_h / ‖√f ϕ_h‖_{L²}`, `ϕ_h = Σ_m (u_h)_m φ_m` and `f = νΣf`; the constant depends
on the data, not on `h` or `u_h`. -/
theorem lemma_29 (data : NeutronData) (lamMin : ℝ)
    (hmin : IsLeast (weakEigenvalues data) lamMin) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsAdmissible data n →
      ∀ (u : Node 3 n → ℝ) (k : ℝ), IsTopEigvec data n u k →
        |uniformVec n ⬝ᵥ vhat data n u - thetaH data n u| ≤
          C * (1 / (n : ℝ)) ^ (1 / 2 : ℝ) := by sorry

end NeutronDiffQ
