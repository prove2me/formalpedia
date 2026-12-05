-- Prove2me | Theorems.hex_d0.hex_a2.Thm_FiniteEnergyPlane_exists_isCompatibleXiStructure_xiCoordC_eq
-- name    : FiniteEnergyPlane.exists_isCompatibleXiStructure_xiCoordC_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:35.147587+00:00
-- url     : https://prove2.me/theorems/d0a2f2a5-cc2f-5005-9b08-03c8c2c79337
-- title:
--   Compatible complex structures on ξ from upper-half-plane-valued functions
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, with contact structure $\xi=\ker\lambda_0\cap TS$, and let $Z_1,Z_2$ be Hryniewicz's global frame of $\xi$. Let $\tau:\mathbb{R}^4\to\mathbb{C}$ be smooth with $\operatorname{Im}\tau>0$ everywhere, and write $\tau=\sigma+i\rho$. Then there is a smooth $d\lambda_0$-compatible complex structure $J$ on $\xi$ (`IsCompatibleXiStructure H J`) whose matrix in the frame $Z_1,Z_2$ at $x\in S$ is
--   $$\begin{pmatrix}\sigma & -(1+\sigma^2)/\rho\ \rho & -\sigma\end{pmatrix},\qquad \text{evaluated at }\tau(x).$$
--   That is, for $x\in S$ and $v\in\xi_x$ with frame coordinates $p+iq$ (`xiCoordC H x v`), the frame coordinates of $J(x)v$ are $(\sigma p-(1+\sigma^2)q/\rho)+i(\rho p-\sigma q)$.
--
--   Every compatible complex structure on a $2$-dimensional symplectic vector space has this form for a unique point of the upper half-plane, so this statement turns smooth upper-half-plane-valued functions into smooth compatible structures on $\xi$ with prescribed values.
--
--   **Formalization Note** The frame is `ofR4 (HryniewiczCriterion.xiFrame1/2 (fun z => H (ofR4 z)) (toR4 x))`, and `xiCoordC H x v` gives the coordinates of `v` in it. `J` must be smooth as a map `V 1 → (V 1 →L[ℝ] V 1)` on all of `V 1`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3 (Lemma 3.5)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Compatible complex structures on `ξ` from upper-half-plane-valued functions. Let
`τ : V 1 → ℂ` be smooth with `Im τ > 0` everywhere, and write `τ = σ + iρ`. Then there is a
smooth compatible complex structure `J` on `ξ` which, in Hryniewicz's global frame `Z₁, Z₂`, is
the matrix `[[σ, -(1 + σ²)/ρ], [ρ, -σ]]`. That is, for `x ∈ S` and `v ∈ ξ_x` with frame coordinates
`p + iq = xiCoordC H x v`, the frame coordinates of `J(x) v` are
`(σ p - (1 + σ²) q / ρ) + i (ρ p - σ q)`, evaluated at `τ(x)`. -/
theorem exists_isCompatibleXiStructure_xiCoordC_eq (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (τ : V 1 → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (him : ∀ y, 0 < (τ y).im) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧
      ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        xiCoordC H x (J x v) =
          ⟨(τ x).re * (xiCoordC H x v).re -
              (1 + (τ x).re ^ 2) / (τ x).im * (xiCoordC H x v).im,
            (τ x).im * (xiCoordC H x v).re - (τ x).re * (xiCoordC H x v).im⟩ := by
  sorry

end FiniteEnergyPlane
