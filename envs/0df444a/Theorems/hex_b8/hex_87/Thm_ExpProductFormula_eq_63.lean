-- Prove2me | Theorems.hex_b8.hex_87.Thm_ExpProductFormula_eq_63
-- name    : ExpProductFormula.eq_63
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:21.498229+00:00
-- url     : https://prove2.me/theorems/b8875795-7bdf-5226-84e9-f166250ddceb
-- title:
--   Eq. (63): G₄ is a fourth-order approximant of the time-ordered exponential (corrected: middle block coefficient 1 − 4s₂, not s₂; A, B smooth)
-- statement:
--   Let $\mathbb A$ be a complete normed complex algebra, $A,B:\mathbb R\to\mathbb A$ smooth, $H=A+B$, $s_2=1/(4-\sqrt[3]4)$. With blocks $\mathrm{blk}(c,\tau)=e^{-(i/2)c\Delta tA(\tau)}e^{-ic\Delta tB(\tau)}e^{-(i/2)c\Delta tA(\tau)}$, $G_4(t+\Delta t;t)=\mathrm{blk}(s_2,t+\frac{2-s_2}2\Delta t)\,\mathrm{blk}(s_2,t+\frac{2-3s_2}2\Delta t)\,\mathrm{blk}(1-4s_2,t+\frac12\Delta t)\,\mathrm{blk}(s_2,t+\frac{3s_2}2\Delta t)\,\mathrm{blk}(s_2,t+\frac{s_2}2\Delta t)$. The propagator $U$ of $H$ exists and for every such $U$ and $t$, $G_4(t+\Delta t;t)=U(t+\Delta t,t)+O(\Delta t^5)$.
--
--   Differences from the source:
--   - correction: second (explicit) form of (63): the middle block e^{−(i/2)s₂ΔtA(t+Δt/2)}e^{−is₂ΔtB(t+Δt/2)}e^{−(i/2)s₂ΔtA(t+Δt/2)} → middle block with coefficient 1 − 4s₂; reason: typo: the first form of (63) and the recursion (43) give 1 − 4s₂; with s₂ the total time is 5s₂Δt ≠ Δt, so the printed product is not even consistent to first order (planning numerics: error ratio 2^0.86 per halving, versus 2^4.88 for the corrected product)
--   - correction: A(t), B(t) time dependent, regularity not stated → A, B smooth; reason: some regularity is necessary: with 𝔸 = ℂ, A(s) = √|s|, B = 0, at t = 0 the exponent of G₄ is −i·0.6742…Δt^{3/2} against −i(2/3)Δt^{3/2} for U, so G₄ − U is not O(Δt⁵); excluded: time dependence that is not C^∞ (the minimal C^m class is not determined by the source)
--   - encoding: T exp(−i∫H) → any propagator U of H (and existence of one); reason: as in Eqs. (57)–(58)
--   - reading: first form of (63) (fractal decomposition of A, B, 𝒯) → not stated separately; G₄ is its explicit evaluation by the shift rule (54), with time arguments t + (2−s₂)Δt/2, t + (2−3s₂)Δt/2, t + Δt/2, t + 3s₂Δt/2, t + s₂Δt/2; reason: 𝒯 is not an element of the algebra; the order claim fixes the time arguments
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (63), p. 10

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting
import Definitions.hex_a5.hex_2d.Def_ExpProductFormula_TimeOrdered

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology
open scoped ContDiff

namespace ExpProductFormula

/-- Eq. (63) (arXiv:math-ph/0506007v1, p. 10; corrected: the middle block of the explicit form
has coefficient `1 − 4s₂`, not `s₂`). Let `𝔸` be a complete normed complex algebra and
`A, B : ℝ → 𝔸` smooth, `H = A + B`, `s₂ = 1/(4 − ∛4)` (Eq. (45)). With the blocks
`blk(c, τ) = e^{−(i/2)cΔtA(τ)} e^{−icΔtB(τ)} e^{−(i/2)cΔtA(τ)}`,
`G₄(t+Δt; t) = blk(s₂, t+(2−s₂)Δt/2) blk(s₂, t+(2−3s₂)Δt/2) blk(1−4s₂, t+Δt/2)
 blk(s₂, t+3s₂Δt/2) blk(s₂, t+s₂Δt/2)`
is a fourth-order approximant of the time-ordered exponential: the propagator `U` of `H` exists
and for every such `U` and every `t`, `G₄(t+Δt; t) = U(t+Δt, t) + O(Δt⁵)` as `Δt → 0`. -/
theorem eq_63 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (A B : ℝ → 𝔸) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    (∃ U : ℝ → ℝ → 𝔸, IsPropagator (A + B) U) ∧
      ∀ U : ℝ → ℝ → 𝔸, IsPropagator (A + B) U → ∀ t : ℝ,
        (fun Δt : ℝ => G4 A B t Δt - U (t + Δt) t) =O[𝓝 0] fun Δt => Δt ^ 5 := by sorry

end ExpProductFormula
