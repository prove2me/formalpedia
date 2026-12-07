-- Prove2me | Theorems.hex_d6.hex_4c.Thm_NeutronDiffQ_lemma_30
-- name    : NeutronDiffQ.lemma_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:15.380494+00:00
-- url     : https://prove2.me/theorems/d64c03d8-0a77-5947-9860-f16a17a7cd93
-- title:
--   Lemma 30 — $|\theta_h-\theta|=O(h^{\gamma/(2\pi)})$
-- statement:
--   In the setting of Theorem 14, let $\phi$ be the minimum eigenfunction of Problem 2, positive a.e. and normalized by $\|\phi\|_a=\sqrt{a(\phi,\phi)}=1$, and $\theta=\|\sqrt f\phi\|_{L^1}/\|\sqrt f\phi\|_{L^2}$ with $f=\nu\Sigma_f$. For admissible meshes $h=1/n$ and every eigenvector $u_h$ of $(L_h+A_h)^{-1}C_h$ for its maximum eigenvalue, whose finite element function $\phi_h=\sum_m(u_h)_m\varphi_m$ is taken in the direction $a(\phi,\phi_h)\ge0$,
--   $$|\theta_h-\theta|=\Bigg|\frac{\int_\Omega\sqrt f\,\phi_h}{\|\sqrt f\phi_h\|_{L^2(\Omega)}}-\frac{\|\sqrt f\phi\|_{L^1(\Omega)}}{\|\sqrt f\phi\|_{L^2(\Omega)}}\Bigg|=O\big(h^{\gamma/(2\pi)}\big),$$
--   with a constant depending on the data, not on $h$ or $u_h$.
--
--   This is the second step of Theorem 14: the discrete eigenfunction converges to the continuous one at the rate of Lemma 7.
--
--   **Formalization Note** $h=1/n$. If the region boundaries are such that no mesh is admissible, the statement holds vacuously; the paper assumes admissible meshes exist (Section III.B).
--
--   Differences from the source:
--   - encoding: ϕ_h normalized by ‖ϕ_h‖_a = 1 → no normalization of ϕ_h; reason: θ_h is unchanged by positive rescaling of ϕ_h, and the sign condition a(ϕ, ϕ_h) ≥ 0 is kept
--   - reading: N = (1/h − 1)^d → d = 3; reason: Problems 1-5 are posed on [0, 1]³
--   - reading: Problem 2: (λ, ϕ) is an eigenpair if ϕ ∈ H¹₀(Ω) and a(ϕ, ψ) = λ b(ϕ, ψ) for all ψ ∈ H¹₀(Ω) → ϕ ∈ H¹₀(Ω), ϕ not a.e. zero on Ω, and the same identity (IsWeakEigenpair); reason: with ϕ = 0 every λ would satisfy (11) and λmin would not exist; Problem 1 asks for a nonzero ϕ
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 30, p. 52

import Mathlib
import Definitions.hex_06.hex_52.Def_NeutronDiffQ_Overlap

open MeasureTheory
open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 30** (arXiv:2604.05098v2, p. 52). Let `ϕ` be the minimum eigenfunction of Problem 2,
positive a.e. and normalized by `‖ϕ‖_a = 1` (Lemma 28), and `θ = ‖√f ϕ‖_{L¹}/‖√f ϕ‖_{L²}`. For
admissible meshes `h = 1/n` and every eigenvector `u_h` of `(L_h + A_h)⁻¹ C_h` with maximum
eigenvalue whose finite element function `ϕ_h = Σ_m (u_h)_m φ_m` is taken in the direction
`a(ϕ, ϕ_h) ≥ 0`, `|θ_h − θ| = O(h^{γ/(2π)})` (E29). -/
theorem lemma_30 (data : NeutronData) (lamMin : ℝ) (hmin : IsLeast (weakEigenvalues data) lamMin)
    (ϕ : E3 → ℝ) (hϕ : IsWeakEigenpair data lamMin ϕ)
    (hpos : ∀ᵐ x ∂(volume.restrict Omega), 0 < ϕ x) (hnorm : aForm data ϕ ϕ = 1) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsAdmissible data n →
      ∀ (u : Node 3 n → ℝ) (k : ℝ), IsTopEigvec data n u k →
        0 ≤ aForm data ϕ (feFun n u) →
        |thetaH data n u - thetaCont data ϕ| ≤
          C * (1 / (n : ℝ)) ^ (data.gamma / (2 * Real.pi)) := by sorry

end NeutronDiffQ
