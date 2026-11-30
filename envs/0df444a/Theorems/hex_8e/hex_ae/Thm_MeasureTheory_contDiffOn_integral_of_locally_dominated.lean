-- Prove2me | Theorems.hex_8e.hex_ae.Thm_MeasureTheory_contDiffOn_integral_of_locally_dominated
-- name    : MeasureTheory.contDiffOn_integral_of_locally_dominated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:58:23.749679+00:00
-- url     : https://prove2.me/theorems/8eae159c-baab-53a0-ac67-97ee67e61e9d
-- title:
--   Differentiation under the integral sign to all orders: $D^k\int g(\cdot,y)\,d\mu=\int D^k_z g(\cdot,y)\,d\mu$
-- statement:
--   **Differentiation under the integral sign, to all orders.**
--
--   Let $H$ be a real normed space, $(Y,\mu)$ a measure space, $F$ a real Banach space, $U \subseteq H$ an open set, and $g : H \times Y \to F$. Write $D^k_z g(z,y)$ for the $k$-th Fréchet derivative of $z \mapsto g(z,y)$, a continuous $k$-linear map $H^k \to F$. Assume:
--
--   1. for every $y \in Y$, the map $z \mapsto g(z,y)$ is $C^\infty$ on $U$;
--   2. for every $k \ge 0$ and $z \in U$, the map $y \mapsto D^k_z g(z,y)$ is $\mu$-a.e. strongly measurable;
--   3. (local domination) for every $k \ge 0$ and $z \in U$ there are $\varepsilon > 0$ and an integrable function $b : Y \to \mathbb{R}$ such that, for $\mu$-a.e. $y$,
--   $$\|D^k_z g(z',y)\| \le b(y) \qquad \text{for all } z' \text{ with } \|z' - z\| < \varepsilon.$$
--
--   Then the parametric integral $G(z) = \int_Y g(z,y)\,d\mu(y)$ is $C^\infty$ on $U$; for every $k$ and $z \in U$ the map $y \mapsto D^k_z g(z,y)$ is Bochner integrable; and
--   $$D^k G(z) = \int_Y D^k_z g(z,y)\,d\mu(y) \qquad (z \in U,\ k \ge 0).$$
--
--   This is the iterated form of the classical theorem on differentiation under the integral sign. It is the tool used to show that convolutions with smooth kernels of full support, such as the heat kernel, are smooth, with derivatives given by differentiating the kernel.
--
--   **Formalization Note** $D^k$ is Mathlib's `iteratedFDeriv ℝ k`, and $C^\infty$ on $U$ is `ContDiffOn ℝ ∞`. The domination hypothesis is stated with the ball inside the almost-everywhere quantifier, as in Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le`.
-- source:
--   G. B. Folland, Real Analysis: Modern Techniques and Their Applications, 2nd ed., Wiley 1999, Theorem 2.27(b) (differentiation under the integral sign), applied inductively to all orders; used in J. K. Hunter, Notes on Partial Differential Equations, UC Davis lecture notes (revised 6/18/2014), Chapter 5, proof of Theorem 5.5, p. 131, https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf

import Mathlib
open MeasureTheory Filter Topology
open scoped ContDiff

/-- Smoothness of a parametric integral under local domination of all derivatives
(differentiation under the integral sign, iterated): if `z ↦ g z y` is `C^∞` on an open set `U`
for every `y`, every iterated derivative `y ↦ D^k_z g(z, y)` is a.e.-strongly measurable, and is
dominated, locally uniformly in `z ∈ U`, by an integrable function of `y`, then
`G(z) = ∫ g(z, y) dμ(y)` is `C^∞` on `U`, all the differentiated integrands are integrable, and
`D^k G(z) = ∫ D^k_z g(z, y) dμ(y)` for `z ∈ U`. -/
theorem MeasureTheory.contDiffOn_integral_of_locally_dominated {H Y F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set H} (hU : IsOpen U) (g : H → Y → F)
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun z => g z y) U)
    (hmeas : ∀ (k : ℕ), ∀ z ∈ U,
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) μ)
    (hdom : ∀ (k : ℕ), ∀ z ∈ U, ∃ ε > 0, ∃ b : Y → ℝ, Integrable b μ ∧
      ∀ᵐ y ∂μ, ∀ z' ∈ Metric.ball z ε, ‖iteratedFDeriv ℝ k (fun z => g z y) z'‖ ≤ b y) :
    ContDiffOn ℝ ∞ (fun z => ∫ y, g z y ∂μ) U ∧
    (∀ (k : ℕ), ∀ z ∈ U,
      Integrable (fun y => iteratedFDeriv ℝ k (fun z => g z y) z) μ) ∧
    ∀ (k : ℕ), ∀ z ∈ U, iteratedFDeriv ℝ k (fun z => ∫ y, g z y ∂μ) z =
      ∫ y, iteratedFDeriv ℝ k (fun z => g z y) z ∂μ := by sorry
