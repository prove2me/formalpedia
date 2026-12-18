-- Prove2me | Theorems.hex_d1.hex_29.Thm_CoupledMinMaxHardness_theorem_3_2
-- name    : CoupledMinMaxHardness.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:19.429566+00:00
-- url     : https://prove2.me/theorems/d1293a83-159b-55ed-9f00-23ff9aaae429
-- title:
--   Theorem 3.2 — LR-LocalMinMax-Indep and GDAFixedPoint-Indep are PPAD-hard at constant parameters for bilinear objectives and linear constraints
-- statement:
--   There are universal constants such that:
--
--   * **LR-LocalMinMax-Indep** (Problem 5: $\nu>0$, $\delta<\sqrt{2\epsilon/L}$, $K_1(y),K_2(x)\neq\emptyset$ on the cube) restricted to the instances with $\epsilon=\epsilon_0$, $\delta=\delta_0$, $L\le c_L$, $G\le c_G\sqrt d$, $\sup\|\nabla f\|_\infty\le c_\infty$, a bilinear objective $f(x,y)=x^\top By+a^\top x+b^\top y+k$ on the cube (convex-concave) and linear constraints (no bilinear term in any piece of $g_1,g_2$), is PPAD-hard;
--   * **GDAFixedPoint-Indep** (Problem 7) restricted to the instances with $\alpha=\alpha_0$, $L\le c_L$, $G\le c_G\sqrt d$, $\sup\|\nabla f\|_\infty\le c_\infty$, a bilinear objective and linear constraints, is PPAD-hard.
--
--   $\epsilon_0,\delta_0,\alpha_0$ are positive rationals and $c_L,c_G,c_\infty$ reals fixed before any instance; the relaxation $\nu>0$ is part of each instance. PPAD-hardness is with respect to polynomial-time search reductions on the encoded promise problems.
--
--   Differences from the source:
--   - reading: Given a δ > 0, … PPAD-hard for G = O(√d), sup‖∇f‖∞ = O(1), L, ϵ = O(1), and δ = Ω(1) → there are rationals ϵ₀, δ₀ > 0 and reals c_L, c_G, c_∞, chosen before all instances, such that the class with ϵ = ϵ₀, δ = δ₀, L ≤ c_L, G ≤ c_G√d and sup‖∇f‖∞ ≤ c_∞, a bilinear objective and linear constraints is PPAD-hard; reason: asymptotic bounds over the instance family with universal constants; the proofs (pp. 47, 50) fix δ = γρ*/15 and ϵ = γρ*²/60 from the constant ρ* of Theorem 3.4; fixing ϵ and δ exactly is the narrowest class
--   - reading: GDAFixedPoint is PPAD-hard for αGDA, L = O(1), G = O(√d) and sup‖∇f‖∞ = O(1) → there are a rational α₀ > 0 and reals c_L, c_G, c_∞, chosen before all instances, such that the class with α = α₀, L ≤ c_L, G ≤ c_G√d and sup‖∇f‖∞ ≤ c_∞, a bilinear objective and linear constraints is PPAD-hard; reason: Theorem 3.1 prints 'for αGDA, L = O(1)'; Theorem 1.1 (p. 3) and Appendix E (pp. 49, 51: hard for any α < ρ*²/120) make α a constant
--   - reading: convex-concave (bilinear) objective → f(x, y) = xᵀBy + aᵀx + bᵀy + k on [0,1]^{2d}; reason: the reduction's objective xᵀ(Dy + c) (p. 49) has this form; it is convex-concave
--   - reading: linear constraints → every piece of g₁ and g₂ has B = 0 (affine in (x, y)); reason: p. 9: 'g₁ and g₂ are defined without the bilinear components'
--   - reading: algebraic circuits: a directed acyclic graph with gates {+, ∗, max, ×c}, also described with out-degree one and as a tree (p. 24) → straight-line circuits whose gates may be reused, with gates +, ∗, max, ×c and rational constant leaves, well-behaved (at most log₂ size(C) multiplications on any path to an output); reason: the paper adopts the model of Fearnley et al. (footnote 11), whose circuits are DAGs with constants; the affine gradients Dx + c of the paper's own reductions (p. 46) need constants
--   - encoding: or output ⊥ if no such point exists → the code of ⊥ is an answer exactly when no real point satisfies the conditions; every other answer is the code of a rational point; reason: answers of a Turing-model search problem are finite strings
--   - encoding: PPAD-hard → CEPolytopeHard.PPADHard: every problem of the published QuasiStrictNE.PPAD reduces to the encoded promise search problem by a polynomial-time Levin reduction (CardinalMatching.SearchReduces); reason: the reductions between total search problems of Appendix A (p. 24), on concrete binary encodings
-- source:
--   arXiv:2411.03248v3, Theorem 3.2, p. 14 (proof Appendix E.2, pp. 49-51)

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Theorem 3.2** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Theorem 3.2,
p. 14). "Given a δ > 0, LR-LocalMinMax-Indep with convex-concave (bilinear) objective and linear
constraints is PPAD-hard for G = O(√d), sup_{x,y∈[0,1]^d} ∥∇f(x, y)∥∞ = O(1), L, ϵ = O(1), and
δ = Ω(1). Moreover, GDAFixedPoint-Indep with convex-concave objective and linear constraints is
PPAD-hard for αGDA = O(1), G = O(√d), L = O(1) and sup_{x,y∈[0,1]^d} ∥∇f(x, y)∥∞ = O(1)."

There are universal constants such that LR-LocalMinMax-Indep restricted to the instances with
`ϵ = ϵ₀`, `δ = δ₀`, `L ≤ c_L`, `G ≤ c_G √d`, `sup ∥∇f∥∞ ≤ c_∞`, a bilinear objective
`f(x, y) = xᵀBy + aᵀx + bᵀy + k` and linear constraints is PPAD-hard, and GDAFixedPoint-Indep
restricted to the instances with `α = α₀`, `L ≤ c_L`, `G ≤ c_G √d`, `sup ∥∇f∥∞ ≤ c_∞`, a bilinear
objective and linear constraints is PPAD-hard.

**Formalization Note** The constants are chosen before every instance. The relaxation `ν > 0` is
part of the instance and is not fixed (Problems 5 and 7, p. 12). A bilinear objective is
convex-concave. PPAD-hardness is the published `CEPolytopeHard.PPADHard`. -/
theorem theorem_3_2 :
    (∃ (ε₀ δ₀ : ℚ) (cL cG cInf : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧
      CEPolytopeHard.PPADHard (lrLocalMinMaxIndep fun I =>
        I.ε = ε₀ ∧ I.δ = δ₀ ∧ (I.L : ℝ) ≤ cL ∧ (I.G : ℝ) ≤ cG * Real.sqrt I.d ∧
        I.toFun.GradInfBound cInf ∧ I.toFun.Bilinear ∧ I.toMMCore.LinearConstraints)) ∧
    (∃ (α₀ : ℚ) (cL cG cInf : ℝ), 0 < α₀ ∧
      CEPolytopeHard.PPADHard (gdaFixedPointIndep fun I =>
        I.α = α₀ ∧ (I.L : ℝ) ≤ cL ∧ (I.G : ℝ) ≤ cG * Real.sqrt I.d ∧
        I.toFun.GradInfBound cInf ∧ I.toFun.Bilinear ∧ I.toMMCore.LinearConstraints)) := by sorry

end CoupledMinMaxHardness
