-- Prove2me | Theorems.hex_92.hex_ae.Thm_FiniteEnergyPlane_tendstoUniformlyOn_of_dist_symplCoord_lt
-- name    : FiniteEnergyPlane.tendstoUniformlyOn_of_dist_symplCoord_lt
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T23:18:24.227111+00:00
-- url     : https://prove2.me/theorems/92ae3d2f-f8df-5952-9fa0-df9accae1304
-- title:
--   Closeness in symplectization coordinates gives uniform convergence
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level carrying a $d\lambda_0$-compatible complex structure $J$ on $\xi$, and identify $\mathbb{R}^4\setminus\{0\}$ with the symplectization $\mathbb{R}\times S$ through $y\mapsto(a(y),\mathrm{pr}(y))$. Let $K'\subseteq\mathbb{C}$ be compact, $u_0:K'\to\mathbb{R}^4$ continuous and nonvanishing, and $u_k$ maps with $\eta_k\to0$ such that for all large $k$ and all $w\in K'$, $u_k(w)\neq0$ and $\mathrm{dist}\big((a,\mathrm{pr})(u_k(w)),(a,\mathrm{pr})(u_0(w))\big)<\eta_k$. Then $u_k\to u_0$ uniformly on $K'$.
--
--   This converts closeness of curves measured in the symplectization coordinates into ordinary uniform convergence in $\mathbb{R}^4$.
--
--   **Formalization Note** $(a,\mathrm{pr})$ is `symplCoord H` and $\mathbb{R}^4$ is `V 1`. The compatible structure `J` only enters through the hypotheses of the setting.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11

import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Closeness in the symplectization coordinates gives uniform convergence. Let `S = H⁻¹(1)` be strictly
star-shaped with a compatible complex structure `J` on `ξ`, `K' ⊆ ℂ` compact and `u₀` continuous and
nonvanishing on `K'`. If `η k → 0` and, for all large `k`, `u k` does not vanish on `K'` and
`(aCoord, proj) ∘ u k` is `η k`-close to `(aCoord, proj) ∘ u₀` at every point of `K'`, then `u k → u₀`
uniformly on `K'`. -/
theorem tendstoUniformlyOn_of_dist_symplCoord_lt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (K' : Set ℂ) (hK' : IsCompact K')
    (u₀ : ℂ → V 1) (hu₀c : ContinuousOn u₀ K') (hu₀ne : ∀ w ∈ K', u₀ w ≠ 0) (u : ℕ → ℂ → V 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hclose : ∀ᶠ k in atTop, ∀ w ∈ K', u k w ≠ 0 ∧
      dist (symplCoord H (u k w)) (symplCoord H (u₀ w)) < η k) :
    TendstoUniformlyOn u u₀ atTop K' := by
  sorry

end FiniteEnergyPlane
