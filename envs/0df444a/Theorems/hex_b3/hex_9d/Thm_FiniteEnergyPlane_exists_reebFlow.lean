-- Prove2me | Theorems.hex_b3.hex_9d.Thm_FiniteEnergyPlane_exists_reebFlow
-- name    : FiniteEnergyPlane.exists_reebFlow
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:22.299868+00:00
-- url     : https://prove2.me/theorems/b39d4aae-7e0b-5ff5-90ab-71eaf40795ba
-- title:
--   A global smooth flow extending the Reeb flow of a star-shaped level
-- statement:
--   Let $S=H^{-1}(1)\subset V_n=\mathbb{R}^{2n+2}$ be a strictly star-shaped level, with Liouville form $\lambda_0$ and Reeb field $R$ of $\lambda_0|_S$.
--
--   Then there is a jointly smooth map $\Phi:\mathbb{R}\times V_n\to V_n$, $(t,x)\mapsto\Phi_t(x)$, such that:
--
--   1. $\Phi_0=\mathrm{id}$ and $\Phi_s\circ\Phi_t=\Phi_{s+t}$ for all $s,t$;
--   2. every differential $D\Phi_t(x)$ is injective;
--   3. $H\circ\Phi_t=H$ on all of $V_n$;
--   4. for $x\in S$ and every $t$: $\frac{d}{dt}\Phi_t(x)=R(\Phi_t(x))$, $D\Phi_t(x)\,R(x)=R(\Phi_t(x))$, and $\lambda_0(\Phi_t x)\big(D\Phi_t(x)v\big)=\lambda_0(x)(v)$ for every $v$ with $dH(x)v=0$.
--
--   So the Reeb flow of $S$ extends to a smooth flow of the whole space that preserves every level of $H$, and on $S$ it preserves the contact form. It is used to push surfaces in $S$ along the Reeb direction by prescribed amounts.
--
--   **Formalization Note** $V_n$ is `V n`, $\lambda_0(x)(v)$ is `liouville x v`, and $R$ is `reeb H`. The flow is a function `Φ : ℝ → V n → V n`, and its smoothness is `ContDiff ℝ ∞` of the uncurried map on `ℝ × V n`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2; H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A global smooth flow extending the Reeb flow of a strictly star-shaped level `S = H⁻¹(1)`:
there is a jointly smooth one-parameter group `Φ` of maps of `V n` with injective differentials
which preserves `H`, and which at every point `x ∈ S` moves along the Reeb field, maps `R(x)` to
`R(Φₜ x)` under its differential, and preserves `λ₀` on `ker dH(x)`. -/
theorem exists_reebFlow {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → V n → V n, ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧ (∀ t x, H (Φ t x) = H x) ∧
      ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
        fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) ∧
        ∀ v, fderiv ℝ H x v = 0 → liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v := by
  sorry

end FiniteEnergyPlane
