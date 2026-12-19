-- Prove2me | Theorems.hex_ba.hex_91.Thm_CarbonPricingTraffic_section_1_2_braess_minimum_tollbooth
-- name    : CarbonPricingTraffic.section_1_2_braess_minimum_tollbooth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:44:51.39283+00:00
-- url     : https://prove2.me/theorems/ba91bbea-738e-5f6a-9eeb-7723e8906d98
-- title:
--   Minimum tollbooths on the Braess network: one zero-revenue toll enforces the system optimum
-- statement:
--   Section 1.2 of the source recalls two lines of work on road tolls. First, the toll vectors that induce the system-optimal flow form a polyhedron (Bergendorff et al., Hearn and Ramana, Larsson and Patriksson). Second, Bai et al. and Bai and Rubin look for a toll vector in this polyhedron with minimal support: the *minimum tollbooth problem*. This theorem solves both problems exactly on the Braess network.
--
--   **The network.** One commodity of demand $1$ travels from $s$ to $t$ over five edges:
--
--   | edge | $e_0=sv$ | $e_1=vt$ | $e_2=sw$ | $e_3=wt$ | $e_4=vw$ |
--   |---|---|---|---|---|---|
--   | travel time $\ell_e(z)$ | $z$ | $1$ | $1$ | $z$ | $0$ |
--
--   There are three paths: $p_0=e_0e_1$, $p_1=e_2e_3$, and the zig-zag path $p_2=e_0e_4e_3$. The load of edge $e$ under a path flow $x$ is $z_e(x)=\sum_{p\ni e}x_p$. A toll vector $\theta\in\mathbb R^5$ charges $\theta_e$ on edge $e$, so path $p$ has cost
--   $$c^\theta_p(x)=\sum_{e\in p}\bigl(\ell_e(z_e(x))+\theta_e\bigr).$$
--   The total travel time is $T(x)=\sum_e \ell_e(z_e(x))\,z_e(x)$ and the toll revenue is $R(\theta,x)=\sum_e\theta_e\,z_e(x)$. Let $x^*$ be the flow with $x^*_{p_0}=x^*_{p_1}=\tfrac12$ and $x^*_{p_2}=0$.
--
--   **Statement.**
--
--   1. **System optimum.** $x^*$ is feasible, $T(x^*)=\tfrac32$, and $x^*$ is the unique feasible flow of minimum total travel time.
--   2. **Toll polyhedron.** For every $\theta\in\mathbb R^5$, $x^*$ is a Wardrop equilibrium for $c^\theta$ if and only if
--   $$\theta_0+\theta_1=\theta_2+\theta_3\qquad\text{and}\qquad \theta_1+\tfrac12\le\theta_3+\theta_4 .$$
--   3. **Minimum tollbooths.** Let $\theta$ be supported on a single edge $e_k$, that is, $\theta_e=0$ for $e\ne e_k$. Then $x^*$ is a Wardrop equilibrium for $c^\theta$ if and only if $k=4$ and $\theta_4\ge\tfrac12$. In particular, the untolled equilibrium is not optimal, one tollbooth suffices, and its only possible location is the middle edge $e_4$.
--   4. **The single toll is strong and free.** For every $t\ge\tfrac12$, the toll $t$ on $e_4$ alone makes $x^*$ the *unique* Wardrop equilibrium, and it collects revenue $R=0$.
--   5. **Marginal-cost tolls.** The marginal-cost tolls $\theta_e=z_e(x^*)\,\ell_e'(z_e(x^*))$, namely $\theta=(\tfrac12,0,0,\tfrac12,0)$, also make $x^*$ a Wardrop equilibrium. They use two tollbooths and collect revenue $\tfrac12$.
--
--   Compared with Pigouvian pricing, an optimal toll can thus need fewer tolled edges and raise no revenue at all. The toll is placed on an edge that carries no traffic in the optimum: it only removes the incentive to deviate onto the zig-zag path.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8: toll vectors inducing the system optimum form a polyhedron (Bergendorff et al. [6], Hearn-Ramana [28], Larsson-Patriksson [37]); minimal-support toll vectors (Bai et al. [2,3], Bai-Rubin [1]); minimal revenue (Dial [18,19]); Braess network [8]

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Minimum tollbooths on the Braess network** (Section 1.2, p. 8: Bergendorff et al.,
Hearn–Ramana and Larsson–Patriksson show that the toll vectors inducing the system optimum form a
polyhedron; Bai et al. and Bai–Rubin seek a toll vector in that polyhedron with minimal support).

Braess network: edges `e₀ = sv` (`ℓ = z`), `e₁ = vt` (`ℓ = 1`), `e₂ = sw` (`ℓ = 1`),
`e₃ = wt` (`ℓ = z`), `e₄ = vw` (`ℓ = 0`); one commodity of demand `1` with paths
`p₀ = e₀e₁`, `p₁ = e₂e₃`, `p₂ = e₀e₄e₃`.  A toll vector `θ : Fin 5 → ℝ` adds `θ_e` to every
path through `e`. -/
theorem section_1_2_braess_minimum_tollbooth :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : Fin 5 → Fin 3 → ℝ := ![![1, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 1, 1], ![0, 0, 1]]
    let ℓ : Fin 5 → ℝ → ℝ := ![fun z => z, fun _ => 1, fun _ => 1, fun z => z, fun _ => 0]
    let load : N.Flow → Fin 5 → ℝ := fun x e => ∑ p : Fin 3, A e p * x ⟨(), p⟩
    let c : (Fin 5 → ℝ) → N.Flow → N.Flow :=
      fun θ x ip => ∑ e : Fin 5, A e ip.2 * (ℓ e (load x e) + θ e)
    let T : N.Flow → ℝ := fun x => ∑ e : Fin 5, ℓ e (load x e) * load x e
    let rev : (Fin 5 → ℝ) → N.Flow → ℝ := fun θ x => ∑ e : Fin 5, θ e * load x e
    let xs : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 0 else 1 / 2
    let θmc : Fin 5 → ℝ := ![1 / 2, 0, 0, 1 / 2, 0]
    -- the system optimum: `xs` is the unique minimizer of total travel time
    (xs ∈ N.feasible ∧ T xs = 3 / 2 ∧ ∀ y ∈ N.feasible, T xs ≤ T y ∧ (T y = T xs → y = xs)) ∧
    -- the toll polyhedron of `xs`
    (∀ θ : Fin 5 → ℝ, N.IsWardrop (c θ) xs ↔ θ 0 + θ 1 = θ 2 + θ 3 ∧ θ 1 + 1 / 2 ≤ θ 3 + θ 4) ∧
    -- minimum tollbooths: a toll supported on one edge `k` enforces `xs` iff `k = e₄`, `θ₄ ≥ 1/2`
    (∀ (k : Fin 5) (θ : Fin 5 → ℝ), (∀ e, e ≠ k → θ e = 0) →
      (N.IsWardrop (c θ) xs ↔ k = 4 ∧ 1 / 2 ≤ θ 4)) ∧
    -- such a single toll enforces `xs` as the unique equilibrium and collects no revenue
    (∀ t : ℝ, 1 / 2 ≤ t →
      (∀ x : N.Flow, N.IsWardrop (c (fun e => if e = 4 then t else 0)) x → x = xs) ∧
      rev (fun e => if e = 4 then t else 0) xs = 0) ∧
    -- the marginal-cost tolls `θ_e = x_e ℓ'_e(x_e)` use two tollbooths and collect `1/2`
    (N.IsWardrop (c θmc) xs ∧ rev θmc xs = 1 / 2) := by sorry

end CarbonPricingTraffic
