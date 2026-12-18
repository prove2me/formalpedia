-- Prove2me | Theorems.hex_96.hex_62.Thm_CoupledMinMaxHardness_lemma_3_5
-- name    : CoupledMinMaxHardness.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:20.121135+00:00
-- url     : https://prove2.me/theorems/966299a6-a8af-5155-8cbe-8b2c400516ad
-- title:
--   Lemma 3.5 (corrected: product structure of the relaxed slices K^ν) — an α-fixed point of GDA is locally optimal against single-coordinate deviations
-- statement:
--   Let $f$ be $G$-Lipschitz and $L$-smooth with gradient $(\nabla_xf,\nabla_yf)$ on $[0,1]^{2d}$ with $\sup_{x,y\in[0,1]^d}\|\nabla f(x,y)\|_\infty\le G_\infty$, and let $g_1,g_2$ be constraint functions of the form (4) with values in $[-1,1]$. Assume there are intervals with $K_1^\nu(y)=\times_{j\in[d]}K^\nu_{1,j}(y_j)$ for all $y\in[0,1]^d$ and $K_2^\nu(x)=\times_{j\in[d]}K^\nu_{2,j}(x_j)$ for all $x\in[0,1]^d$. Let $(x^\star,y^\star)\in K_1^\nu(y^\star)\times K_2^\nu(x^\star)$ satisfy $\|(x^\star,y^\star)-F^\nu_{GDA}(x^\star,y^\star)\|\le\alpha$. Then for every $i\in[d]$ and every single-component deviation $x'=(x'_i,x^\star_{-i})\in K_1^\nu(y^\star)$ with $\|x'-x^\star\|\le\delta$, $f(x^\star,y^\star)\le f(x',y^\star)+\alpha(1+G_\infty)+\frac L2\delta^2$, and for every $y'=(y'_i,y^\star_{-i})\in K_2^\nu(x^\star)$ with $\|y'-y^\star\|\le\delta$, $f(x^\star,y^\star)\ge f(x^\star,y')-\alpha(1+G_\infty)-\frac L2\delta^2$. The same holds if only $\|(x^\star,y^\star)-F^\nu_{GDA}(x^\star,y^\star)\|_\infty\le\alpha$.
--
--   Differences from the source:
--   - correction: K₁(y) = ×ⱼ K₁,ⱼ(yⱼ) and K₂(x) = ×ⱼ K₂,ⱼ(xⱼ) (unrelaxed slices) → K₁^ν(y) = ×ⱼ K^ν₁,ⱼ(yⱼ) and K₂^ν(x) = ×ⱼ K^ν₂,ⱼ(xⱼ) (the slices F^ν_GDA projects onto); reason: the proof (p. 46) projects coordinatewise onto K₁^ν(y⋆) and Appendix E.2 (p. 51) checks the hypothesis for the enlarged sets; with the printed hypothesis the lemma fails for ν > 0: d = 16, f = −∑xⱼ, g₁ = ∑xⱼ/16, g₂ ≡ −1, ν = 1/1600, x⋆ = 0, α = 1/400, δ = 1/100, L = 1 (DISPROOF.md); for ν = 0 it is the printed hypothesis
--   - generalization: (x⋆, y⋆) ∈ K₁(y⋆) × K₂(x⋆) → (x⋆, y⋆) ∈ K₁^ν(y⋆) × K₂^ν(x⋆); reason: the proof uses only x⋆ᵢ ∈ K^ν₁,ᵢ(y⋆ᵢ); K ⊆ K^ν, so this covers the printed case, and Appendix E.2 applies the lemma to relaxed GDA fixed points
--   - reading: y′ = (y′ᵢ, y⋆) → y′ = (y′ᵢ, y⋆₋ᵢ); reason: typo: a single-component deviation, as for x′
--   - encoding: G∞ = sup_{x,y∈[0,1]^d} ∥∇f(x, y)∥∞ → any G∞ with ∥∇ₓf∥∞, ∥∇_y f∥∞ ≤ G∞ on the cube; reason: the conclusion is monotone in G∞, so it is equivalent to the statement with the supremum
--   - encoding: intervals K₁,ⱼ(yⱼ) → order-connected subsets Iⱼ(t) ⊆ ℝ, depending only on (j, yⱼ); reason: an interval of ℝ is an order-connected set
--   - generalization: ν ≥ 0 (GDAFixedPoint, p. 11) → ν any real number; reason: the proof (p. 46) uses only the product structure of the relaxed slices, assumed for the given ν; ν ≥ 0 is a special case
-- source:
--   arXiv:2411.03248v3, Lemma 3.5, p. 18 (proof pp. 45-46)

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax
import Definitions.hex_17.hex_34.Def_CoupledMinMaxHardness_GDA

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma 3.5** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma 3.5, p. 18,
proved pp. 45-46), corrected. "Assume that for all y ∈ [0, 1]^d there exist d intervals
{K₁,ⱼ(yⱼ)}_{j∈[d]} such that K₁(y) = ×_{j∈[d]} K₁,ⱼ(yⱼ) and d intervals {K₂,ⱼ(xⱼ)}_{j∈[d]} such that
K₂(x) = ×_{j∈[d]} K₂,ⱼ(xⱼ). Let (x⋆, y⋆) ∈ K₁(y⋆) × K₂(x⋆) satisfy
∥(x⋆, y⋆) − F^ν_GDA(x⋆, y⋆)∥ ≤ α. Then, for all i ∈ [d] and all single-component deviation
x′ = (x′ᵢ, x⋆₋ᵢ), y′ = (y′ᵢ, y⋆) it holds
f(x⋆, y⋆) ≤ f(x′, y⋆) + α(1 + G∞) + L/2 δ² ∀x′ ∈ K₁^ν(y⋆) and ∥x′ − x⋆∥ ≤ δ,
f(x⋆, y⋆) ≥ f(x⋆, y′) − α(1 + G∞) − L/2 δ² ∀y′ ∈ K₂^ν(x⋆) and ∥y′ − y⋆∥ ≤ δ,
where G∞ = sup_{x,y∈[0,1]^d} ∥∇f(x, y)∥∞. The statement holds even if we only have
∥(x⋆, y⋆) − F^ν_GDA(x⋆, y⋆)∥∞ ≤ α."

**Formalization Note** The product-of-intervals hypothesis is placed on the relaxed slices
`K₁^ν(y)`, `K₂^ν(x)` onto which `F^ν_GDA` projects (the proof, p. 46, projects coordinatewise onto
`K₁^ν(y⋆)`; Appendix E.2, p. 51, verifies it for the enlarged sets), and `(x⋆, y⋆)` is required to
lie in `K₁^ν(y⋆) × K₂^ν(x⋆)`; for `ν = 0` this is the printed lemma. With the hypothesis on `K₁`
only, the lemma fails for `ν > 0` (see `DISPROOF.md`). `y′ = (y′ᵢ, y⋆₋ᵢ)`. `G∞` enters as an upper
bound `sup ∥∇f∥∞ ≤ G∞` on the cube; `f` is `G`-Lipschitz and `L`-smooth with gradient
`(∇ₓf, ∇_y f)`. Both the Euclidean and the infinity-norm residual versions are stated. -/
theorem lemma_3_5 {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g1 g2 : List (BPiece d)) (hg1 : ConstraintOK g1) (hg2 : ConstraintOK g2)
    (ν α δ Ginf : ℝ) (hGinf : M.GradInfBound Ginf)
    (hprod1 : ∃ I1 : Fin d → ℝ → Set ℝ, (∀ j t, (I1 j t).OrdConnected) ∧
      ∀ y ∈ cube d, K1 g1 ν y = Set.pi Set.univ (fun j => I1 j (y j)))
    (hprod2 : ∃ I2 : Fin d → ℝ → Set ℝ, (∀ j t, (I2 j t).OrdConnected) ∧
      ∀ x ∈ cube d, K2 g2 ν x = Set.pi Set.univ (fun j => I2 j (x j)))
    (x y : Fin d → ℝ) (hx : x ∈ K1 g1 ν y) (hy : y ∈ K2 g2 ν x) :
    (gdaResidual M g1 g2 ν x y ≤ α →
      (∀ i : Fin d, ∀ x' ∈ K1 g1 ν y, (∀ j, j ≠ i → x' j = x j) → nrm (x' - x) ≤ δ →
        M.f x y ≤ M.f x' y + α * (1 + Ginf) + L / 2 * δ ^ 2) ∧
      (∀ i : Fin d, ∀ y' ∈ K2 g2 ν x, (∀ j, j ≠ i → y' j = y j) → nrm (y' - y) ≤ δ →
        M.f x y ≥ M.f x y' - α * (1 + Ginf) - L / 2 * δ ^ 2)) ∧
    (gdaResidualInf M g1 g2 ν x y ≤ α →
      (∀ i : Fin d, ∀ x' ∈ K1 g1 ν y, (∀ j, j ≠ i → x' j = x j) → nrm (x' - x) ≤ δ →
        M.f x y ≤ M.f x' y + α * (1 + Ginf) + L / 2 * δ ^ 2) ∧
      (∀ i : Fin d, ∀ y' ∈ K2 g2 ν x, (∀ j, j ≠ i → y' j = y j) → nrm (y' - y) ≤ δ →
        M.f x y ≥ M.f x y' - α * (1 + Ginf) - L / 2 * δ ^ 2)) := by sorry

end CoupledMinMaxHardness
