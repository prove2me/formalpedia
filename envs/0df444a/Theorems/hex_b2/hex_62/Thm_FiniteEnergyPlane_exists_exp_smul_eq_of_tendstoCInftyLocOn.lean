-- Prove2me | Theorems.hex_b2.hex_62.Thm_FiniteEnergyPlane_exists_exp_smul_eq_of_tendstoCInftyLocOn
-- name    : FiniteEnergyPlane.exists_exp_smul_eq_of_tendstoCInftyLocOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-08T06:32:14.733171+00:00
-- url     : https://prove2.me/theorems/b262500e-2619-554f-a319-b855b4d252f0
-- title:
--   Maps $C^\infty_{loc}$-close to a plane through a Reeb trajectory meet a translate of it nearby
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $y$ a Reeb trajectory, $t_0\in\mathbb{R}$, and $u_0:\mathbb{C}\to\mathbb{R}^4$ a $C^1$ map with $u_0(0)=y(t_0)$ such that, for every $v\neq0$, $D(\mathrm{proj}\circ u_0)(0)\,v$ is not a multiple of the Reeb vector $R(\mathrm{proj}\,u_0(0))$. If $C^1$ maps $v_k:\mathbb{C}\to\mathbb{R}^4$ converge to $u_0$ in $C^\infty_{loc}(\mathbb{C})$, then there are $s_k\to0$ and $t_k\to t_0$ in $\mathbb{R}$ and $z_k\to0$ in $\mathbb{C}$ such that, for all large $k$,
--
--   $$e^{2s_k}\,v_k(z_k)=y(t_k).$$
--
--   So every map close enough to $u_0$ meets the trajectory, after an $\mathbb{R}$-translation in the symplectization, near $y(t_0)$. This is the first step of the proof of Hryniewicz's Lemma 7.3 (3): the map $(s,z,t)\mapsto e^{2s}u_0(z)-y(t)$ is a local diffeomorphism at $(0,0,t_0)$, and the perturbation $(s,z,t)\mapsto e^{2s}(v_k(z)-u_0(z))$ is $C^1$-small near that point.
--
--   **Formalization Note** The hypotheses on $u_0$ are those of `exists_equiv_hasStrictFDerivAt_exp_smul_sub`; for a fast plane $u_0$ the transversality hypothesis is `isFastPlane_immersion_transverse`. $C^\infty_{loc}$ convergence is `JHolomorphic.TendstoCInftyLocOn v u₀ Set.univ`.
-- source:
--   U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. Amer. Math. Soc. 364 (2012), 1859-1931, arXiv:0812.4076, proof of Lemma 7.3 (3)

import Definitions.hex_62.hex_74.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `S = H⁻¹(1)` be strictly star-shaped, `y` a Reeb trajectory and `u₀ : ℂ → V 1` a `C¹` map with
`u₀ 0 = y t₀`, such that `D(proj ∘ u₀)(0) v` is never a multiple of the Reeb vector at `proj (u₀ 0)`
for `v ≠ 0`. If `C¹` maps `vₖ` converge to `u₀` in `C^∞_loc(ℂ)`, then there are `sₖ → 0`, `zₖ → 0`
and `tₖ → t₀` with `e^{2sₖ} vₖ(zₖ) = y(tₖ)` for all large `k`: nearby maps meet the trajectory, up
to an `ℝ`-translation, near `y(t₀)`. -/
theorem exists_exp_smul_eq_of_tendstoCInftyLocOn (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u₀ : ℂ → V 1) (hu₀ : ContDiff ℝ 1 u₀) (y : ℝ → V 1)
    (hy : IsReebTrajectory H y) (t₀ : ℝ) (h0 : u₀ 0 = y t₀)
    (htr : ∀ v : ℂ, v ≠ 0 → ∀ c : ℝ,
      fderiv ℝ (fun z => proj H (u₀ z)) 0 v ≠ c • reeb H (proj H (u₀ 0)))
    (v : ℕ → ℂ → V 1) (hv : ∀ k, ContDiff ℝ 1 (v k))
    (hlim : JHolomorphic.TendstoCInftyLocOn v u₀ Set.univ) :
    ∃ (s : ℕ → ℝ) (z : ℕ → ℂ) (t : ℕ → ℝ), Tendsto s atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 t₀) ∧ ∀ᶠ k in atTop, Real.exp (2 * s k) • v k (z k) = y (t k) := by
  sorry

end FiniteEnergyPlane
