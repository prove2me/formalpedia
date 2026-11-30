-- Prove2me | Theorems.hex_8f.hex_8a.Thm_FiniteEnergyPlane_eq_liouville_smul_reeb_of_hasDerivAt_of_mem_range
-- name    : FiniteEnergyPlane.eq_liouville_smul_reeb_of_hasDerivAt_of_mem_range
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T11:08:17.056239+00:00
-- url     : https://prove2.me/theorems/8f8a94b0-b1d9-50b3-b71f-41d904a4bf4e
-- title:
--   A curve inside a prime periodic Reeb orbit is tangent to the Reeb field
-- statement:
--   Let $S = H^{-1}(1) \subset \mathbb{R}^{2n+2}$ be a strictly star-shaped level, $P = (x, T)$ a prime periodic Reeb orbit on $S$, and $\gamma : \mathbb{R} \to \mathbb{R}^{2n+2}$ a curve with derivative $\gamma'$ at $\theta_0$ such that $\gamma(\theta) \in x(\mathbb{R})$ for all $\theta$ near $\theta_0$. Then $\gamma'$ lies on the Reeb line: $\gamma' = \lambda_0(\gamma(\theta_0))(\gamma')\, R(\gamma(\theta_0))$.
--
--   **Role.** The image of a prime periodic orbit is an embedded circle whose tangent line is spanned by the Reeb field; every curve that runs inside it (for instance the boundary circle of a disk spanning the orbit) is tangent to $R$.
--
--   **Formalization Note** `liouville x v` is $\lambda_0(x)(v)$ and `reeb H x` is $R(x)$; since $\lambda_0(R) = 1$ on $S$, the coefficient is the only possible one.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), Section 4; U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), arXiv:0812.4076

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology Asymptotics

/-- A curve that stays, near `θ₀`, inside the image of a prime periodic Reeb orbit has its
derivative at `θ₀` on the Reeb line: `γ'(θ₀) = λ₀(γ'(θ₀)) R(γ(θ₀))`. -/
theorem eq_liouville_smul_reeb_of_hasDerivAt_of_mem_range {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsPrime) (γ : ℝ → V n)
    (γ' : V n) (θ₀ : ℝ) (hγ : HasDerivAt γ γ' θ₀)
    (hmem : ∀ᶠ θ in 𝓝 θ₀, γ θ ∈ Set.range P.x) :
    γ' = liouville (γ θ₀) γ' • reeb H (γ θ₀) := by
  sorry

end FiniteEnergyPlane
