-- Prove2me | Theorems.hex_83.hex_09.Thm_ExpProductFormula_eq_25_33_34
-- name    : ExpProductFormula.eq_25_33_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:38.720888+00:00
-- url     : https://prove2.me/theorems/83093577-616b-5b06-aa51-2a983542c7cb
-- title:
--   Eq. (25) and Eqs. (33)–(34): e^{τK}, e^{τV} are the kinetic and potential flows and every exponential product of them conserves phase-space volume
-- statement:
--   On $\mathbb R^d\times\mathbb R^d$ with $H(p,q)=K(p)+V(q)$, let $e^{\tau K}(p,q)=(p,q+\tau\nabla K(p))$ and $e^{\tau V}(p,q)=(p-\tau\nabla V(q),q)$ (Eqs. (33)–(34)). (a) $\tau\mapsto e^{\tau K}z$ starts at $z$ and solves $\dot p=0$, $\dot q=\nabla K(p)$ (the Hamilton system with only the kinetic energy); $\tau\mapsto e^{\tau V}z$ starts at $z$ and solves $\dot p=-\nabla V(q)$, $\dot q=0$. (b) For every $\tau$, $e^{\tau K}$ and $e^{\tau V}$ preserve Lebesgue measure on phase space, and so does every finite product of them with arbitrary real step sizes, in particular the Trotter approximant $(e^{(t/n)K}e^{(t/n)V})^n$ of (25) (symplectic integrator).
--
--   Differences from the source:
--   - reading: symplecticity, read by the paper as conservation of the phase-space volume → preservation of Lebesgue measure (MeasurePreserving volume volume); reason: p. 4 identifies symplecticity with conservation of phase-space volume
--   - generalization: K, V of a Hamilton system (differentiable) → arbitrary K, V : ℝ^d → ℝ; ∇ is Mathlib's gradient (0 where not differentiable); reason: the flows and the volume preservation hold for any gradient field; for differentiable K, V this is the paper's statement
--   - encoding: Trotter approximant (e^{(t/n)K}e^{(t/n)V})ⁿ and products of the form (3) → every finite list of (K or V, step) pairs; reason: covers (25) and every product (3)
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (25) and Eqs. (33)–(34), p. 4

import Mathlib
import Definitions.hex_57.hex_98.Def_ExpProductFormula_Hamilton

set_option autoImplicit false

open MeasureTheory

namespace ExpProductFormula

/-- Eq. (25) and Eqs. (33)–(34) (arXiv:math-ph/0506007v1, pp. 4–5). On the phase space
`ℝ^d × ℝ^d` of `(p, q)` with `H(p, q) = K(p) + V(q)`, let
`e^{τK}(p, q) = (p, q + τ ∇K(p))` and `e^{τV}(p, q) = (p − τ ∇V(q), q)` (Eqs. (33)–(34)).
(a) `τ ↦ e^{τK}z` is the time evolution of the Hamilton system with only the kinetic energy: it
starts at `z` and solves `ṗ = 0`, `q̇ = ∇K(p)`; likewise `τ ↦ e^{τV}z` starts at `z` and solves
`ṗ = −∇V(q)`, `q̇ = 0`.
(b) For every `τ`, `e^{τK}` and `e^{τV}` conserve the phase-space volume (Lebesgue measure), and
so does every exponential product of them with arbitrary real step sizes — in particular the
Trotter approximant `(e^{(t/n)K} e^{(t/n)V})ⁿ` of Eq. (25) (symplectic integrator). -/
theorem eq_25_33_34 (d : ℕ) (K V : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ z : Phase d, drift K 0 z = z ∧ ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => drift K τ z)
        ((0 : EuclideanSpace ℝ (Fin d)), gradient K (drift K t z).1) t) ∧
    (∀ z : Phase d, kick V 0 z = z ∧ ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => kick V τ z)
        (-gradient V (kick V t z).2, (0 : EuclideanSpace ℝ (Fin d))) t) ∧
    (∀ τ : ℝ, MeasurePreserving (drift K τ) volume volume) ∧
    (∀ τ : ℝ, MeasurePreserving (kick V τ) volume volume) ∧
    (∀ l : List (Bool × ℝ), MeasurePreserving (splitFlow K V l) volume volume) := by sorry

end ExpProductFormula
