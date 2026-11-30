-- Prove2me | Theorems.hex_db.hex_24.Thm_CasiniHuerta_Geometry_requirements
-- name    : CasiniHuerta.Geometry.requirements
-- status  : Open
-- author  : @naimengye
-- created : 2026-11-25T18:34:29.338148+00:00
-- url     : https://prove2.me/theorems/db24bc9a-1021-4385-8903-b7e568aa2e8c
-- title:
--   Section 5 (a)–(g) — the extensive function with positive decreasing $C$ satisfies the requirements on $I(A,B)$ (corrected: $0<C(0^+)<\infty$ added)
-- statement:
--   Let the space-time dimension be $D = n+1\ge2$. Let $C$ be twice continuously differentiable on $(0,\infty)$, positive and decreasing ($C\ge0$, $C'\le0$), with a finite nonzero ultraviolet value $0 < \lim_{l\to0^+}C(l) < \infty$. Let $F, G$ be given by (22)–(23) and let $I(A,B)$ be the flux (13) of the bi-current (15) between spatial regions $A, B$ (bounded $C^1$ pieces of space-like $C^1$ graphs $t = f(x)$), with future unit normals and induced volume elements. Writing $\hat A$ for the causal completion (domain of dependence) of $A$, and calling $A, B$ spatially separated when their closures are space-like separated, the following hold for spatially separated regions:
--
--   1. (a) $I(A,B)$ depends only on $(\hat A,\hat B)$, and $I(A,B) = I(B,A)$;
--   2. (b) $I$ is invariant under proper orthochronous Poincaré transformations: if $\hat A' = P(\hat A)$ and $\hat B' = P(\hat B)$ then $I(A',B') = I(A,B)$;
--   3. (c) $I(A,B)\ge0$;
--   4. (d) if $\hat A\subseteq\hat C$ then $I(A,B)\le I(C,B)$;
--   5. (e) $I(A, B+\vec x)\to0$ as $|\vec x|\to\infty$ for spatial translations $\vec x$;
--   6. (f) for regions $A, B, C$ of a common space-like surface, $I(A,B,C) = I(A,B) + I(A,C) - I(A,B\cup C)$ is invariant under permutations of $A, B, C$;
--   7. (g) for two identical axis-parallel cubes of side $a$ in $t = 0$ with parallel faces at distance $L$, there are $c_1, c_2, L_0>0$ with
--   $$c_1\,L^{-(D-2)}\le I(A,B)\le c_2\,L^{-(D-2)}\quad(0<L<L_0)$$
--   for $D\ge3$, and the same with $\log(1/L)$ in place of $L^{-(D-2)}$ for $D = 2$.
--
--   The paper presents (27) with a positive decreasing $C$ as the first explicit solution of this list of axioms for the universal part of a relativistic entropy function.
--
--   Differences from the source:
--   - correction: a positive, decreasing C(l) solves (a)–(g) → C ≥ 0, C' ≤ 0 and additionally 0 < lim_{l→0⁺} C(l) < ∞; reason: (g) fails without it: for C ≡ 0, I ≡ 0; for C(l) = log(1 + 1/l) in D = 2 (positive, decreasing), I between two intervals at distance L grows like log²(1/L). The paper's own C(0), the ultraviolet value used in (28)–(49), is finite and positive. Excluded cases: C ≡ 0 and C unbounded or vanishing at 0⁺
--   - reading: C differentiated freely → C twice continuously differentiable on (0, ∞); reason: F and G of (22)–(23) contain C', and the conservation (14) used in (a) differentiates them, so the paper's setting needs C twice differentiable; continuity of C'' is the regularity under which the Gauss theorem behind (a) applies, and excludes only C that are twice but not continuously twice differentiable
--   - reading: C(l) positive and decreasing → C(l) ≥ 0 and C'(l) ≤ 0 for l > 0; reason: the constraints (20) and (21) are non-strict
--   - reading: pairs of spatially separated causally complete sets; Poincaré transformations; inclusion of causally complete sets → spatial regions = bounded C¹ domains over space-like C¹ graphs t = f(x) with |∇f| < 1; causal completion = double causal complement A''; spatially separated = closures space-like separated; (b) and (d) phrased on the causal completions; reason: the paper's causally complete sets are the domains of dependence of spatial sets, which in Minkowski space are the double causal complements
--   - reading: (f) I(A, B, C) with B ∪ C → A, B, C regions of one common space-like surface t = f(x), B ∪ C the union on that surface; reason: the union of causally complete sets is formed on a common Cauchy surface; by (a) the value does not depend on which surface is used
--   - reading: (g) I(A, B) diverges as L^{−(D−2)} (or log L for D = 2) → two-sided bounds c₁ L^{−(D−2)} ≤ I ≤ c₂ L^{−(D−2)} (c₁ log(1/L) ≤ I ≤ c₂ log(1/L) for D = 2) for small L, for axis-parallel open cubes of side a in t = 0; reason: 'diverges as' fixes the order of growth, not a constant; other placements of the cubes follow by (b)
--   - encoding: space-time dimension D → D = n + 1 with n ≥ 1 spatial dimensions; reason: same instances
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 12 (PDF 12), requirement (a); p. 13 (PDF 13), requirements (b)–(g) and the sentence 'The expression (27) with a positive, decreasing C(l), gives the first known explicit solution to this set of constraints.'

import Mathlib
import Definitions.hex_f5.hex_1c.Def_CasiniHuerta_Current_Minkowski
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction
import Definitions.hex_83.hex_4e.Def_CasiniHuerta_Geometry_SpatialRegion

open Filter Topology Matrix CasiniHuerta.Current

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Section 5, requirements (a)–(g), pp. 12–13 (PDF 12–13): "The expression (27)
with a positive, decreasing `C(l)` gives the first known explicit solution to this set of
constraints."

Space-time dimension `D = n + 1 ≥ 2`. Let `C` be twice continuously differentiable on `(0, ∞)`,
positive (`C ≥ 0`) and decreasing (`C' ≤ 0`), with a finite nonzero ultraviolet value
`0 < C(0⁺) < ∞`; let `F, G` be given by (22)–(23) and `I` the flux (13) of the bi-current (15)
through spatial regions (bounded `C¹` pieces of space-like graphs `t = f(x)`). Then:
(a) `I(A, B)` depends only on the causal completions `Â, B̂`, and `I(A, B) = I(B, A)`;
(b) `I` is invariant under proper orthochronous Poincaré transformations;
(c) `I(A, B) ≥ 0`;
(d) `I` is monotonically increasing under inclusion of causal completions;
(e) `I(A, B + x⃗) → 0` for spatial translations with `|x⃗| → ∞`;
(f) `I(A, B, C) = I(A, B) + I(A, C) - I(A, B ∪ C)` is invariant under permutations of `A, B, C`
    (regions of a common space-like surface);
(g) for two identical axis-parallel cubes of side `a` in `t = 0` with parallel faces at distance
    `L`, `I` diverges as `L^{-(D-2)}` (as `log(1/L)` for `D = 2`) when `L → 0⁺`: it is bounded
    above and below by positive multiples of that function for all small `L`.
All statements are for spatially separated pairs (the closures are space-like separated). -/
theorem requirements (n : ℕ) (hn : 1 ≤ n) (C : ℝ → ℝ) (hC : ContDiffOn ℝ 2 C (Set.Ioi 0))
    (hCpos : ∀ l : ℝ, 0 < l → 0 ≤ C l) (hCdec : ∀ l : ℝ, 0 < l → deriv C l ≤ 0)
    (hC0 : ∃ c₀ : ℝ, 0 < c₀ ∧ Tendsto C (𝓝[>] 0) (𝓝 c₀)) :
    let I := fluxMI n (fOfC (n + 1) C) (gOfC (n + 1) C)
    -- (a) a function of the causally complete sets, and symmetric
    ((∀ (f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) (U₁ U₂ V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))),
        IsSpatialRegion f₁ U₁ → IsSpatialRegion f₂ U₂ → IsSpatialRegion g₁ V₁ →
        IsSpatialRegion g₂ V₂ →
        SpatiallySeparated f₁ U₁ g₁ V₁ → SpatiallySeparated f₂ U₂ g₂ V₂ →
        causalCompletion (regionSet f₁ U₁) = causalCompletion (regionSet f₂ U₂) →
        causalCompletion (regionSet g₁ V₁) = causalCompletion (regionSet g₂ V₂) →
        I f₁ U₁ g₁ V₁ = I f₂ U₂ g₂ V₂) ∧
      (∀ (f g : EuclideanSpace ℝ (Fin n) → ℝ) (U V : Set (EuclideanSpace ℝ (Fin n))),
        IsSpatialRegion f U → IsSpatialRegion g V → SpatiallySeparated f U g V →
        I f U g V = I g V f U)) ∧
    -- (b) Poincaré invariance
    (∀ (Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsProperOrthochronous Λ →
      ∀ (a : Fin (n + 1) → ℝ) (f g f' g' : EuclideanSpace ℝ (Fin n) → ℝ)
        (U V U' V' : Set (EuclideanSpace ℝ (Fin n))),
        IsSpatialRegion f U → IsSpatialRegion g V → IsSpatialRegion f' U' →
        IsSpatialRegion g' V' →
        SpatiallySeparated f U g V → SpatiallySeparated f' U' g' V' →
        causalCompletion (regionSet f' U') = (fun p => Λ *ᵥ p + a) '' causalCompletion (regionSet f U) →
        causalCompletion (regionSet g' V') = (fun p => Λ *ᵥ p + a) '' causalCompletion (regionSet g V) →
        I f' U' g' V' = I f U g V) ∧
    -- (c) positivity
    (∀ (f g : EuclideanSpace ℝ (Fin n) → ℝ) (U V : Set (EuclideanSpace ℝ (Fin n))),
      IsSpatialRegion f U → IsSpatialRegion g V → SpatiallySeparated f U g V → 0 ≤ I f U g V) ∧
    -- (d) monotonicity under inclusion
    (∀ (f h g : EuclideanSpace ℝ (Fin n) → ℝ) (U W V : Set (EuclideanSpace ℝ (Fin n))),
      IsSpatialRegion f U → IsSpatialRegion h W → IsSpatialRegion g V →
      SpatiallySeparated f U g V → SpatiallySeparated h W g V →
      causalCompletion (regionSet f U) ⊆ causalCompletion (regionSet h W) →
      I f U g V ≤ I h W g V) ∧
    -- (e) clustering under large spatial translations
    (∀ (f g : EuclideanSpace ℝ (Fin n) → ℝ) (U V : Set (EuclideanSpace ℝ (Fin n))),
      IsSpatialRegion f U → IsSpatialRegion g V →
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) => I f U (fun y => g (y - x)) ((· + x) '' V))
        (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) ∧
    -- (f) permutation symmetry of the tripartite information
    (∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (U V W : Set (EuclideanSpace ℝ (Fin n))),
      IsSpatialRegion f U → IsSpatialRegion f V → IsSpatialRegion f W →
      SpatiallySeparated f U f V → SpatiallySeparated f U f W → SpatiallySeparated f V f W →
      (I f U f V + I f U f W - I f U f (V ∪ W) = I f V f U + I f V f W - I f V f (U ∪ W)) ∧
      (I f U f V + I f U f W - I f U f (V ∪ W) = I f U f W + I f U f V - I f U f (W ∪ V))) ∧
    -- (g) short-distance divergence for two parallel cubes
    (∀ a : ℝ, 0 < a →
      (2 ≤ n → ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < L₀ ∧ ∀ L ∈ Set.Ioo 0 L₀,
        c₁ / L ^ (n - 1) ≤
          I 0 {x | ∀ i, 0 < x i ∧ x i < a} 0
            ((· + (a + L) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ''
              {x | ∀ i, 0 < x i ∧ x i < a}) ∧
        I 0 {x | ∀ i, 0 < x i ∧ x i < a} 0
            ((· + (a + L) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ''
              {x | ∀ i, 0 < x i ∧ x i < a}) ≤ c₂ / L ^ (n - 1)) ∧
      (n = 1 → ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < L₀ ∧ ∀ L ∈ Set.Ioo 0 L₀,
        c₁ * Real.log (1 / L) ≤
          I 0 {x | ∀ i, 0 < x i ∧ x i < a} 0
            ((· + (a + L) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ''
              {x | ∀ i, 0 < x i ∧ x i < a}) ∧
        I 0 {x | ∀ i, 0 < x i ∧ x i < a} 0
            ((· + (a + L) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ''
              {x | ∀ i, 0 < x i ∧ x i < a}) ≤ c₂ * Real.log (1 / L))) := by sorry

end CasiniHuerta.Geometry
