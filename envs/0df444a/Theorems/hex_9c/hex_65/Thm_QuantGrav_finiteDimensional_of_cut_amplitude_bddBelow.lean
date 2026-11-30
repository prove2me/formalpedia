-- Prove2me | Theorems.hex_9c.hex_65.Thm_QuantGrav_finiteDimensional_of_cut_amplitude_bddBelow
-- name    : QuantGrav.finiteDimensional_of_cut_amplitude_bddBelow
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:30:45.401439+00:00
-- url     : https://prove2.me/theorems/9c6511ba-60b8-4a23-8339-e258d2166040
-- title:
--   Finite dimension from signed cut amplitudes bounded below (Basala, H3c)
-- statement:
--   Let $H$ and $K$ be complex inner product spaces, and let $C:H\to K$ be a continuous complex-linear map. Fix real numbers $c,\gamma,\delta,B$ with $c>0$ and $\gamma>0$. Assume $\lVert Cv\rVert^2\ge c\lVert v\rVert^2$ for every $v\in H$.
--
--   Suppose that if $H$ is infinite-dimensional, then for every $N\in\mathbb N$ there exist $n\ge N$, an orthonormal family $(e_i)_{i=1}^n$ in $H$, and $\Delta\in\mathbb R$ with
--   $$
--   \Delta\le \frac{\delta}{2}-\gamma
--   \quad\text{and}\quad
--   -B\le \left(\sum_{i=1}^n\lVert Ce_i\rVert^2\right)\left(\Delta-\frac{\delta}{2}\right).
--   $$
--   Then $H$ is finite-dimensional over $\mathbb C$. This is Michael Basala’s criterion H3c for the signed closed cuts in Eq. (5.38). The response margin $\gamma$ and the lower bound $-B$ are uniform in the cut.
--
--   [Basala’s original Lean theorem](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/8a53ac06c587b2d8dfe75b91751a93554640bbc5/QuantGrav/Diamond/ClosedCuts.lean#L159-L178) · [MIT license](https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/8a53ac06c587b2d8dfe75b91751a93554640bbc5/LICENSE)
-- source:
--   https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/8a53ac06c587b2d8dfe75b91751a93554640bbc5/QuantGrav/Diamond/ClosedCuts.lean#L159-L178

/-
Authors: Michael Basala.
Ported from QuantGrav/Diamond/ClosedCuts.lean. This port changes the imports
and the declaration names and visibility needed by Prove2Me.
https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/8a53ac06c587b2d8dfe75b91751a93554640bbc5/QuantGrav/Diamond/ClosedCuts.lean#L159-L178

MIT License

Copyright (c) 2026 Michael Basala

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

open scoped BigOperators ComplexInnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem QuantGrav.finiteDimensional_of_cut_amplitude_bddBelow (C : H →L[ℂ] K) {c γ δ B : ℝ} (hc : 0 < c)
    (hγ : 0 < γ) (hlow : ∀ v : H, c * ‖v‖ ^ 2 ≤ ‖C v‖ ^ 2)
    (hcuts : ¬FiniteDimensional ℂ H → ∀ N : ℕ, ∃ (n : ℕ) (e : Fin n → H) (Δ : ℝ),
      N ≤ n ∧ Orthonormal ℂ e ∧ Δ ≤ δ / 2 - γ ∧ -B ≤ (∑ i, ‖C (e i)‖ ^ 2) * (Δ - δ / 2)) :
    FiniteDimensional ℂ H := by sorry
