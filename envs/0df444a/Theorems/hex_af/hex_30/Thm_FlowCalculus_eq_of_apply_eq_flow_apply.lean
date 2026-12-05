-- Prove2me | Theorems.hex_af.hex_30.Thm_FlowCalculus_eq_of_apply_eq_flow_apply
-- name    : FlowCalculus.eq_of_apply_eq_flow_apply
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:16.891674+00:00
-- url     : https://prove2.me/theorems/af30aaa8-aeea-5c64-a9a9-91feef06b4e2
-- title:
--   Short flow times keep a transverse compact piece of an embedded surface off the rest of it
-- statement:
--   Let $E$ be a real normed space, let $\Phi:\mathbb{R}\times E\to E$, $(t,x)\mapsto\Phi_t(x)$, be of class $C^1$ with $\Phi_0=\mathrm{id}$, and let $e:\mathbb{C}\to E$ be of class $C^1$. Let $K\subseteq L\subseteq\mathbb{C}$ be compact sets such that $e$ is injective on $L$ and, for every $z\in K$, the map $F(t,w)=\Phi_t(e(w))$ has injective derivative $DF(0,z):\mathbb{R}\times\mathbb{C}\to E$.
--
--   Then there is $\delta>0$ such that whenever $z_1\in L$, $z_2\in K$, $|t|<\delta$ and $e(z_1)=\Phi_t(e(z_2))$, we have $z_1=z_2$.
--
--   So a short-time flow cannot carry a compact piece of an embedded surface, on which the flow direction is transverse, onto another point of the surface. This is used to keep a surface embedded when it is pushed a small amount along a flow.
--
--   **Formalization Note** $\Phi$ is a function `Φ : ℝ → E → E` whose uncurried map on `ℝ × E` is `ContDiff ℝ 1`, and the derivative of $F$ is `fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 (e p.2)) (0, z)`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2; H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

/-- Short flow times cannot move a compact transverse piece of an embedded surface onto the
surface elsewhere. Let `Φ` be a `C¹` family of maps with `Φ 0 = id`, let `e : ℂ → E` be `C¹` and
injective on a compact set `L`, and let `K ⊆ L` be compact with the map `(t, z) ↦ Φ t (e z)` having
injective derivative at `(0, z)` for every `z ∈ K`. Then there is `δ > 0` such that
`e z₁ = Φ t (e z₂)` with `z₁ ∈ L`, `z₂ ∈ K` and `|t| < δ` forces `z₁ = z₂`. -/
theorem FlowCalculus.eq_of_apply_eq_flow_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (Φ : ℝ → E → E) (hΦ : ContDiff ℝ 1 (fun p : ℝ × E => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (e : ℂ → E) (he : ContDiff ℝ 1 e) (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ L) (hinj : Set.InjOn e L)
    (hD : ∀ z ∈ K, Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 (e p.2)) (0, z))) :
    ∃ δ > 0, ∀ z₁ ∈ L, ∀ z₂ ∈ K, ∀ t : ℝ, |t| < δ → e z₁ = Φ t (e z₂) → z₁ = z₂ := by
  sorry
