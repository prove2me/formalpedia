-- Prove2me | Theorems.hex_9c.hex_49.Thm_SimpleOmega94_wire_crossing
-- name    : SimpleOmega94.wire_crossing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:33:54.35984+00:00
-- url     : https://prove2.me/theorems/9c497284-f416-508c-8253-1e4b62608f7b
-- title:
--   Crossing wires over Z (Theorem 3.4)
-- statement:
--   Let $t, u > 0$, set $S := t^2 + u^2$, and let $\delta \in \mathbb{R}$ satisfy $|\delta| < S$. Show that for every $\varepsilon > 0$ and all sufficiently large $n \in \mathbb{N}$, there exist positive integers $q_X, q_Y, R_+, R_-$ with
--   \[
--     \ln q_X \ge n(t - \varepsilon), \qquad \ln q_Y \ge n(u - \varepsilon),
--   \]
--   \[
--     \ln R_+ \le n\bigl(\sqrt{S + \delta} + \varepsilon\bigr), \qquad \ln R_- \le n\bigl(\sqrt{S - \delta} + \varepsilon\bigr),
--   \]
--   and integer tensors $A, B \in \mathbb{Z}^{R_+ \times q_X \times q_Y}$ and $C, D \in \mathbb{Z}^{R_- \times q_X \times q_Y}$ satisfying the crossing-wires identity
--   \[
--     \sum_{r=1}^{R_+} A_{r, x_1, y_1} B_{r, x_2, y_2} + \sum_{r=1}^{R_-} C_{r, x_1, y_2} D_{r, x_2, y_1} = \delta_{x_1, x_2} \delta_{y_1, y_2}
--   \]
--   for all $x_1, x_2 \in \{1, \dots, q_X\}$ and $y_1, y_2 \in \{1, \dots, q_Y\}$.
--
--   Equivalently, over $\mathbb{Z}$ (and hence by base change over every field $K$), the four-site crossed identity tensor $E_{X_+ X_-}(q_X) \otimes E_{Y_+ Y_-}(q_Y)$ decomposes as $T_+ + T_-$, where $T_+$ has flattening rank at most $R_+$ across $X_+ Y_+ \mid X_- Y_-$ and $T_-$ has flattening rank at most $R_-$ across $X_+ Y_- \mid X_- Y_+$. This theorem supplies the quantitative Euclidean obstruction in the proof of the squared-midpoint (CAT(0)) inequality for spectral spaces, replacing linear wire costs $t + u$ by $\sqrt{t^2 + u^2}$ and ruling out non-Euclidean $2$-dimensional normed planes.

import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open scoped BigOperators

namespace SimpleOmega94

/-- **Theorem 3.4 (Crossing wires):** Let `t, u > 0`, `S := t^2 + u^2`, and `|δ| < S`.
For every `ε > 0` and all sufficiently large `n`, there exist integer tensor factorizations
over `ℤ` (hence over every field `K` via `Int.cast`) decomposing the 4-site wire crossing
`E_{X_+ X_-}(q_X) ⊗ E_{Y_+ Y_-}(q_Y) = T_+ + T_-` with `ln q_X ≥ n(t - ε)`,
`ln q_Y ≥ n(u - ε)`, rank of `T_+` across `X_+ Y_+ | X_- Y_-` at most
`exp(n(√(S + δ) + ε))`, and rank of `T_-` across `X_+ Y_- | X_- Y_+` at most
`exp(n(√(S - δ) + ε))`. -/
theorem wire_crossing (t u δ ε : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hδ : |δ| < t ^ 2 + u ^ 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (qX qY Rpos Rneg : ℕ),
        0 < qX ∧ 0 < qY ∧ 0 < Rpos ∧ 0 < Rneg ∧
        (n : ℝ) * (t - ε) ≤ Real.log (qX : ℝ) ∧
        (n : ℝ) * (u - ε) ≤ Real.log (qY : ℝ) ∧
        Real.log (Rpos : ℝ) ≤ (n : ℝ) * (Real.sqrt (t ^ 2 + u ^ 2 + δ) + ε) ∧
        Real.log (Rneg : ℝ) ≤ (n : ℝ) * (Real.sqrt (t ^ 2 + u ^ 2 - δ) + ε) ∧
        ∃ (A B : Fin Rpos → Fin qX → Fin qY → ℤ)
          (C D : Fin Rneg → Fin qX → Fin qY → ℤ),
          ∀ (x₁ x₂ : Fin qX) (y₁ y₂ : Fin qY),
            (∑ r : Fin Rpos, A r x₁ y₁ * B r x₂ y₂) +
            (∑ r : Fin Rneg, C r x₁ y₂ * D r x₂ y₁) =
            if x₁ = x₂ ∧ y₁ = y₂ then 1 else 0 := by
  sorry

end SimpleOmega94
