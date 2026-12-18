-- Prove2me | Theorems.hex_6f.hex_6a.Thm_CoupledMinMaxHardness_theorem_3_1
-- name    : CoupledMinMaxHardness.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:41.123921+00:00
-- url     : https://prove2.me/theorems/6f6aff51-6404-5c56-bbf0-7d3219e5b39d
-- title:
--   Theorem 3.1 — LR-LocalMinMax-JC and GDAFixedPoint-JC are PPAD-hard at constant ϵ, δ, α, L, G∞ and G = O(√d), for f quadratic in x, linear in y
-- statement:
--   There are universal constants such that:
--
--   * **LR-LocalMinMax-JC** (Problem 4: jointly convex constraints, $K\neq\emptyset$, $\nu=0$, $\delta<\sqrt{2\epsilon/L}$) restricted to the instances with $\epsilon=\epsilon_0$, $\delta=\delta_0$, $L\le c_L$, $G\le c_G\sqrt d$, $\sup_{x,y\in[0,1]^d}\|\nabla f(x,y)\|_\infty\le c_\infty$, and $f$ quadratic in $x$ and linear in $y$ on the cube, is PPAD-hard;
--   * **GDAFixedPoint-JC** (Problem 6) restricted to the instances with $\alpha=\alpha_0$, $L\le c_L$, $G\le c_G\sqrt d$, $\sup\|\nabla f\|_\infty\le c_\infty$ and $f$ quadratic in $x$ and linear in $y$, is PPAD-hard.
--
--   Here $\epsilon_0,\delta_0,\alpha_0$ are positive rationals and $c_L,c_G,c_\infty$ reals, all fixed before any instance (in particular independent of the dimension $d$). The problems are encoded promise search problems in the Turing model (instances: $d$, circuits for $f$ and $\nabla f$, rational constraint pieces and parameters); PPAD-hardness means that every problem in PPAD reduces to them by polynomial-time search reductions.
--
--   Differences from the source:
--   - reading: Given a δ > 0, … PPAD-hard for G = O(√d), sup‖∇f‖∞ = O(1), L, ϵ = O(1), and δ = Ω(1) → there are rationals ϵ₀, δ₀ > 0 and reals c_L, c_G, c_∞, chosen before all instances, such that the class with ϵ = ϵ₀, δ = δ₀, L ≤ c_L, G ≤ c_G√d and sup‖∇f‖∞ ≤ c_∞, and f quadratic in x and linear in y is PPAD-hard; reason: asymptotic bounds over the instance family with universal constants; the proofs (pp. 47, 50) fix δ = γρ*/15 and ϵ = γρ*²/60 from the constant ρ* of Theorem 3.4; fixing ϵ and δ exactly is the narrowest class
--   - reading: GDAFixedPoint is PPAD-hard for αGDA, L = O(1), G = O(√d) and sup‖∇f‖∞ = O(1) → there are a rational α₀ > 0 and reals c_L, c_G, c_∞, chosen before all instances, such that the class with α = α₀, L ≤ c_L, G ≤ c_G√d and sup‖∇f‖∞ ≤ c_∞, and f quadratic in x and linear in y is PPAD-hard; reason: Theorem 3.1 prints 'for αGDA, L = O(1)'; Theorem 1.1 (p. 3) and Appendix E (pp. 49, 51: hard for any α < ρ*²/120) make α a constant
--   - reading: f quadratic in x and linear in y (nonconvex-concave objective) → on the cube, f(x, y) = xᵀQx + xᵀBy + hᵀx + kᵀy + c: a polynomial of total degree at most 2 without terms quadratic in y; reason: Theorem 1.1 (p. 3), the informal version of this theorem, says 'the function f is a degree-2 polynomial quadratic in x and linear in y', and the reduction's objective is 'a second-degree polynomial in x and y' (p. 46); the class implies concavity in y, so no separate nonconvex-concave clause is stated
--   - reading: algebraic circuits: a directed acyclic graph with gates {+, ∗, max, ×c}, also described with out-degree one and as a tree (p. 24) → straight-line circuits whose gates may be reused, with gates +, ∗, max, ×c and rational constant leaves, well-behaved (at most log₂ size(C) multiplications on any path to an output); reason: the paper adopts the model of Fearnley et al. (footnote 11), whose circuits are DAGs with constants; the affine gradients Dx + c of the paper's own reductions (p. 46) need constants
--   - encoding: or output ⊥ if no such point exists → the code of ⊥ is an answer exactly when no real point satisfies the conditions; every other answer is the code of a rational point; reason: answers of a Turing-model search problem are finite strings
--   - encoding: PPAD-hard → CEPolytopeHard.PPADHard: every problem of the published QuasiStrictNE.PPAD reduces to the encoded promise search problem by a polynomial-time Levin reduction (CardinalMatching.SearchReduces); reason: the reductions between total search problems of Appendix A (p. 24), on concrete binary encodings
-- source:
--   arXiv:2411.03248v3, Theorem 3.1, p. 14 (proof Appendix E.1, pp. 46-49)

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Theorem 3.1** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Theorem 3.1,
p. 14). "Given a δ > 0, LR-LocalMinMax-JC with nonconvex-concave objective is PPAD-hard for
G = O(√d), L, ϵ = O(1), δ = Ω(1), and sup_{x,y∈[0,1]^d} ∥∇f(x, y)∥∞ = G∞ = O(1). Moreover,
GDAFixedPoint-JC with nonconvex-concave objective is PPAD-hard for αGDA, L = O(1), G = O(√d) and
sup_{x,y∈[0,1]^d} ∥∇f(x, y)∥∞ = G∞ = O(1). This holds even when f is quadratic in x and linear
in y."

There are universal constants such that:
* LR-LocalMinMax-JC restricted to the instances with `ϵ = ϵ₀`, `δ = δ₀`, `L ≤ c_L`,
  `G ≤ c_G √d`, `sup ∥∇f∥∞ ≤ c_∞`, and `f` quadratic in `x` and linear in `y` on the cube, is
  PPAD-hard;
* GDAFixedPoint-JC restricted to the instances with `α = α₀`, `L ≤ c_L`, `G ≤ c_G √d`,
  `sup ∥∇f∥∞ ≤ c_∞` and `f` quadratic in `x` and linear in `y`, is PPAD-hard.

**Formalization Note** The constants are chosen before, and independently of, every instance
(including its dimension `d`). `ϵ₀, δ₀, α₀` are positive rationals (instance parameters are
rationals); the problem with these exact values is the narrowest class, so its hardness implies the
"O(1)/Ω(1)" claim. "Quadratic in x and linear in y" is a polynomial of total degree at most two
without `y²` terms (Theorem 1.1, p. 3: "a degree-2 polynomial"); "nonconvex-concave" is implied by
"linear in y". The problems are the encoded
promise search problems `lrLocalMinMaxJC` and `gdaFixedPointJC` (Problems 4 and 6, p. 12, with the
local regime `δ < √(2ϵ/L)` and `ν = 0`); PPAD-hardness is the published `CEPolytopeHard.PPADHard`. -/
theorem theorem_3_1 :
    (∃ (ε₀ δ₀ : ℚ) (cL cG cInf : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧
      CEPolytopeHard.PPADHard (lrLocalMinMaxJC fun I =>
        I.ε = ε₀ ∧ I.δ = δ₀ ∧ (I.L : ℝ) ≤ cL ∧ (I.G : ℝ) ≤ cG * Real.sqrt I.d ∧
        I.toFun.GradInfBound cInf ∧ I.toFun.QuadLin)) ∧
    (∃ (α₀ : ℚ) (cL cG cInf : ℝ), 0 < α₀ ∧
      CEPolytopeHard.PPADHard (gdaFixedPointJC fun I =>
        I.α = α₀ ∧ (I.L : ℝ) ≤ cL ∧ (I.G : ℝ) ≤ cG * Real.sqrt I.d ∧
        I.toFun.GradInfBound cInf ∧ I.toFun.QuadLin)) := by sorry

end CoupledMinMaxHardness
