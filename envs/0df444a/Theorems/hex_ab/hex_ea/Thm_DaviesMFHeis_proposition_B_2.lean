-- Prove2me | Theorems.hex_ab.hex_ea.Thm_DaviesMFHeis_proposition_B_2
-- name    : DaviesMFHeis.proposition_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:55.326066+00:00
-- url     : https://prove2.me/theorems/abeaf3d3-22c8-536c-b92f-e1b47f1c7641
-- title:
--   Proposition B.2 — if $[H,R_g]=0$ and $T_J$ is covariant, the Davies generator $\mathcal L_J$ is an intertwiner
-- statement:
--   **Proposition B.2 (Lindbladians inherit symmetries).** Let $H$ be a Hermitian operator on a finite-dimensional Hilbert space, $\{A_a\}_{a\in J}$ a finite family of jump operators, $\gamma$ a weight, and $R:G\to U(\mathcal H)$ a unitary representation of a group $G$. Write $T_J(X)=\sum_a A_a^\dagger XA_a$ and let $\mathcal L_J$ be the Davies generator of Definition 2.5. If for all $g\in G$ and all $X$
--
--   $$[H,R_g]=0\qquad\text{and}\qquad T_J(R_gXR_g^{-1})=R_g\,T_J(X)\,R_g^{-1},$$
--
--   then $\mathcal L_J(R_gXR_g^{-1})=R_g\,\mathcal L_J(X)\,R_g^{-1}$ for all $g\in G$ and $X$.
--
--   This is the general mechanism behind Theorem 3.1.
--
--   Differences from the source:
--   - generalization: Davies generator with the weight of Definition 2.5 (the paper fixes γ = γ_M) → any real weight function γ : ℝ → ℝ; reason: the proof does not use the form of γ; γ = γ_M is a special case
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition B.2, p. 30

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition B.2** (p. 30). If `[H, R_g] = 0` and `T_J(R_g X R_g^{−1}) = R_g T_J(X) R_g^{−1}` for
all `g, X`, then the Davies generator `L_J` is an intertwiner: `L_J(R_g X R_g^{−1}) = R_g L_J(X)
R_g^{−1}` for all `g, X`. -/
theorem proposition_B_2 {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (R : G →* Matrix.unitaryGroup ι ℂ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (γ : ℝ → ℝ)
    {J : Type} [Fintype J] (A : J → Matrix ι ι ℂ)
    (hHR : ∀ g, H * (R g : Matrix ι ι ℂ) = (R g : Matrix ι ι ℂ) * H)
    (hT : ∀ g, ∀ X : Matrix ι ι ℂ,
      jumpTwirl A ((R g : Matrix ι ι ℂ) * X * (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) =
        (R g : Matrix ι ι ℂ) * jumpTwirl A X *
          (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) :
    ∀ g, ∀ X : Matrix ι ι ℂ,
      daviesGen hH γ A
          ((R g : Matrix ι ι ℂ) * X * (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) =
        (R g : Matrix ι ι ℂ) * daviesGen hH γ A X *
          (((R g)⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) := by sorry

end DaviesMFHeis
