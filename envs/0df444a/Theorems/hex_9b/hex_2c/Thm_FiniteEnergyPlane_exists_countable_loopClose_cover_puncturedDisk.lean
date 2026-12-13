-- Prove2me | Theorems.hex_9b.hex_2c.Thm_FiniteEnergyPlane_exists_countable_loopClose_cover_puncturedDisk
-- name    : FiniteEnergyPlane.exists_countable_loopClose_cover_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T22:28:11.071215+00:00
-- url     : https://prove2.me/theorems/9b2cd2ea-feb1-5714-826d-2b68e158f08d
-- title:
--   Punctured disks with nondegenerate negative ends and a periodic loop are covered by countably many closeness neighbourhoods of prescribed size
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level on which every periodic Reeb orbit of period at most $C$ is nondegenerate, and let $\Lambda$ be a separable normed group. Let $B$ be a set of triples $(p,\Gamma,u)$ with $p\in\Lambda$, $\Gamma$ a finite subset of the open unit disk and $u:\mathbb{C}\to\mathbb{R}^{2n+2}$ continuous and nonvanishing on the closed unit disk minus $\Gamma$, such that at every $z\in\Gamma$ the end of $u$ is negative and nondegenerately asymptotic to a periodic Reeb orbit of period at most $C$.
--
--   For $\eta>0$ and triples $b=(p,\Gamma,u)$, $s=(p_0,\Gamma_0,u_0)$, write $\varphi(y)=(a(y),\pi(y))\in\mathbb{R}\times\mathbb{R}^{2n+2}$ for the symplectization coordinate and the radial projection to $S$, with the product metric. Say that $b$ is *$\eta$-close* to $s$ if
--
--   1. $\|p-p_0\|<\eta$;
--   2. there is a bijection $\sigma:\Gamma\to\Gamma_0$ with $|z-\sigma(z)|<\eta$ for all $z\in\Gamma$, such that for every $z\in\Gamma$ and all $(\tau,t)$ with $e^{-2\pi\tau}<2\eta$,
--   $$\operatorname{dist}\big(\varphi(u(z+e^{-2\pi(\tau+it)})),\ \varphi(u_0(\sigma(z)+e^{-2\pi(\tau+it)}))\big)<\eta;$$
--   3. $\operatorname{dist}(\varphi(u(z)),\varphi(u_0(z)))<\eta$ at every point $z$ of the closed unit disk whose distance to $\Gamma\cup\Gamma_0$ is at least $\eta$.
--
--   Let moreover $L$ assign to every triple $b$ a loop $L_b:\mathbb{R}\to\mathbb{C}$, continuous and $1$-periodic for $b\in B$. Then for every function $\varepsilon$ that is positive on $B$ there is a countable subset $\mathcal{S}\subseteq B$ such that every $b\in B$ is $\eta$-close to some $s\in\mathcal{S}$ with, in addition, $|L_b(t)-L_s(t)|<\eta$ for all $t\in\mathbb{R}$, for some $0<\eta\le\varepsilon(s)$.
--
--   Role: a covering statement for spaces of punctured disks with nondegenerate negative ends, used for `FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk_of_family`, where $L_b$ is the boundary loop of a punctured disk in the parameter plane of its spanning disk (Theorem 1.15 of Hofer–Wysocki–Zehnder (1999)). It involves no holomorphic curve equation.
--
--   **Formalization Note** Strict star-shapedness is `IsStrictlyStarShapedLevel`, nondegeneracy is `ReebOrbit.IsNondegenerate`, and the ends are `IsNondegenerateEnd H u (cylEndAt z) Q (-1)` over some `ReebOrbit` $Q$ with `Q.T ≤ C` (periods need not be minimal). The triples are elements of `Λ × Finset ℂ × (ℂ → V n)` with projections `b.1`, `b.2.1`, `b.2.2`; continuity is `ContinuousOn` on `closedBall 0 1 \ Γ`. In the formal statement $\varphi(y)$ is `(aCoord H y, proj H y)` in `ℝ × V n` (sup metric), the point $z+e^{-2\pi(\tau+it)}$ is `cylEndAt z τ t`, the bijection is an `Equiv` between the Finsets coerced to types, and the distance from $z$ to $\Gamma\cup\Gamma_0$ being at least $\eta$ is written `∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w`. The loop is a function `L : Λ × Finset ℂ × (ℂ → V n) → ℝ → ℂ` with `Continuous (L b) ∧ Function.Periodic (L b) 1` for `b ∈ B`; its closeness is `∀ t : ℝ, dist (L b t) (L s t) < η`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Countable covers of punctured disks by closeness neighbourhoods that also control a loop. Let `H` be a strictly star-shaped level
on which every periodic Reeb orbit of period at most `C` is nondegenerate, and let `Λ` be a separable
normed group. Let `B` be a set of triples `(p, Γ, u)` with `Γ` a finite subset of the open unit disk and `u`
continuous and nonvanishing on the closed unit disk minus `Γ`, with a negative end at every `z ∈ Γ`,
nondegenerately asymptotic to an orbit of period at most `C`. For `η > 0` say that `b = (p, Γ, u)` is
`η`-close to `s = (p₀, Γ₀, u₀)` when, writing `φ y = (aCoord H y, proj H y) ∈ ℝ × V n`:
* `‖p - p₀‖ < η`;
* some bijection `σ : Γ ≃ Γ₀` moves each puncture by less than `η`, and at each `z ∈ Γ` the ends agree to
  within `η` in cylindrical coordinates: `dist (φ (u (cylEndAt z s t))) (φ (u₀ (cylEndAt (σ z) s t))) < η`
  whenever `e^{-2πs} < 2η`;
* `dist (φ (u z)) (φ (u₀ z)) < η` at every point `z` of the closed unit disk at distance at least `η` from
  `Γ ∪ Γ₀`.

Let moreover `L` assign to every triple a loop `L b : ℝ → ℂ`, continuous and `1`-periodic for `b ∈ B`.
Then for every positive function `ε` on `B` there is a countable `S ⊆ B` such that every `b ∈ B` is
`η`-close to some `s ∈ S` with `dist (L b t) (L s t) < η` for all `t`, for some `0 < η ≤ ε s`. -/
theorem exists_countable_loopClose_cover_puncturedDisk {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    {Λ : Type} [NormedAddCommGroup Λ] [TopologicalSpace.SeparableSpace Λ]
    (B : Set (Λ × Finset ℂ × (ℂ → V n)))
    (hB : ∀ b ∈ B, (b.2.1 : Set ℂ) ⊆ ball 0 1 ∧ ContinuousOn b.2.2 (closedBall 0 1 \ b.2.1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ b.2.1, b.2.2 z ≠ 0) ∧
      ∀ z ∈ b.2.1, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H b.2.2 (cylEndAt z) Q (-1))
    (L : Λ × Finset ℂ × (ℂ → V n) → ℝ → ℂ)
    (hL : ∀ b ∈ B, Continuous (L b) ∧ Function.Periodic (L b) 1)
    (ε : Λ × Finset ℂ × (ℂ → V n) → ℝ) (hε : ∀ b ∈ B, 0 < ε b) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, ∃ η : ℝ, 0 < η ∧ η ≤ ε s ∧
      ‖b.1 - s.1‖ < η ∧
      (∃ σ : b.2.1 ≃ s.2.1, (∀ z : b.2.1, dist (z : ℂ) (σ z : ℂ) < η) ∧
        ∀ z : b.2.1, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
          dist (aCoord H (b.2.2 (cylEndAt z τ t)), proj H (b.2.2 (cylEndAt z τ t)))
            (aCoord H (s.2.2 (cylEndAt (σ z) τ t)), proj H (s.2.2 (cylEndAt (σ z) τ t))) < η) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ b.2.1 ∪ s.2.1, η ≤ dist z w) →
        dist (aCoord H (b.2.2 z), proj H (b.2.2 z)) (aCoord H (s.2.2 z), proj H (s.2.2 z)) < η) ∧
      ∀ t : ℝ, dist (L b t) (L s t) < η := by
  sorry

end FiniteEnergyPlane
