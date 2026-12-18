-- Prove2me | Theorems.hex_7a.hex_86.Thm_PersuadeLearn_section_4_1
-- name    : PersuadeLearn.section_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:37.548382+00:00
-- url     : https://prove2.me/theorems/7a86c76f-7e30-557d-a6b8-589eb18730df
-- title:
--   Section 4.1 (corrected: l ≥ 2ε resp. n ≥ 1, index slip) — values of 1/D for three grids
-- statement:
--   (i) Standard $\epsilon$-grid with $l=k\epsilon\in\Gamma$, $k\ge2$: $D=2$, attained at the grid point $l-\epsilon$. (ii) Standard $\epsilon$-grid with $l=n\epsilon+\epsilon'$, $0<\epsilon'<\epsilon$, $n\ge1$: $1/D=\epsilon'/(\epsilon'+\epsilon)$, attained at $n\epsilon$. (iii) Binary symmetric signals of precision $p\in(\frac12,1)$, $\Gamma=\{p^z/(p^z+(1-p)^z):z\in\mathbb Z\}$, $l=\frac12$: $\frac1D=\frac{\frac12-\frac{p^{-1}}{p^{-1}+(1-p)^{-1}}}{\frac12-\frac{p^{-2}}{p^{-2}+(1-p)^{-2}}}=2p^2-2p+1$ (attained at the point $1-p$ left of $\frac12$). (iv) Standard grid with the hole $(l-\epsilon',l)$: $1/D\ge\epsilon'/(\epsilon'+\epsilon)$.
--
--   Differences from the source:
--   - correction: l ∈ Γ (any l = kε) gives D = 2 → requires k ≥ 2; reason: for l = ε the only grid point below l is 0, which has no predecessor, so the supremum (5) is empty and D = 1 (the paper's normalization needs z_{−1})
--   - correction: l = nε + ε′ with ε′ < ε gives 1/D = ε′/(ε′ + ε) → requires n ≥ 1 (and 0 < ε′); reason: for n = 0 the supremum is empty and D = 1
--   - correction: "the maximum is obtained at j = −1" → the maximizing ratio is at the grid point l − ε (j = 0 under l = z_1); reason: index slip: (l − z_0)/(l − z_{−1}) = 1/2 is the stated value, and p. 20 says the supremum is obtained at j = 0
--   - generalization: hole grid with ε′ ≫ ε → every ε, ε′ > 0; reason: the bound l − z ≥ ε′ for the last point below the hole holds for all ε, ε′
--   - encoding: binary grid indexed so that 1/2 ∈ Γ → z ↦ p^z/(p^z + (1 − p)^z), z ∈ ℤ, with the index-free D; reason: same grid
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 4.1, pp. 20–21 (PDF 20–21)

import Mathlib
import Definitions.hex_95.hex_b3.Def_PersuadeLearn_GridD
import Definitions.hex_db.hex_a6.Def_PersuadeLearn_SpecialGrids

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Section 4.1, the values of `1/D` (arXiv:2407.13964v1, Section 4.1, pp. 20–21 (PDF 20–21)).
In each example the supremum (5) is attained at the grid point immediately left of `l`.
(i) Standard `ε`-grid with `l ∈ Γ`: `D = 2`, attained at `l − ε`.
(ii) Standard `ε`-grid with `l = nε + ε'`, `0 < ε' < ε`: `1/D = ε'/(ε' + ε)`, attained at `nε`.
(iii) Binary symmetric signals of precision `p ∈ (1/2, 1)`, `Γ = {p^z/(p^z + (1 − p)^z)}`,
`l = 1/2`:
`1/D = (1/2 − p⁻¹/(p⁻¹ + (1−p)⁻¹)) / (1/2 − p⁻²/(p⁻² + (1−p)⁻²)) = 2p² − 2p + 1`, attained at the
grid point `1 − p` left of `1/2`.
(iv) Standard grid with the hole `(l − ε', l)`: `1/D ≥ ε'/(ε' + ε)`.

**Formalization Note.** The text says the on-grid maximum "is obtained at `j = −1`"; under the
normalization `l = z_1` the maximizing index is `j = 0` (the point `l − ε`), an index slip. In
(i) the grid must contain two points below `l` (`l = kε` with `k ≥ 2`): for `l = ε` the
supremum (5) is empty and `D = 1`. Likewise (ii) needs `n ≥ 1`: for `l = ε' < ε` the supremum
is empty. In (iv) any `0 < ε, ε'` is allowed (the text has `ε' ≫ ε`). -/
theorem section_4_1 :
    (∀ (l ε : ℝ) (k : ℕ), 0 < ε → l < 1 → 2 ≤ k → l = k * ε →
      gridD (epsGrid ε) l = 2 ∧
      gridD (epsGrid ε) l = ENNReal.ofReal ((l - (k - 2 : ℝ) * ε) / (l - (k - 1 : ℝ) * ε))) ∧
    (∀ (l ε ε' : ℝ) (n : ℕ), 0 < ε' → ε' < ε → 1 ≤ n → l = n * ε + ε' → l < 1 →
      (gridD (epsGrid ε) l)⁻¹ = ENNReal.ofReal (ε' / (ε' + ε)) ∧
      gridD (epsGrid ε) l = ENNReal.ofReal ((l - (n - 1 : ℝ) * ε) / (l - n * ε))) ∧
    (∀ p : ℝ, 1 / 2 < p → p < 1 →
      (gridD (binGrid p) (1 / 2))⁻¹ =
          ENNReal.ofReal ((1 / 2 - p ^ (-1 : ℤ) / (p ^ (-1 : ℤ) + (1 - p) ^ (-1 : ℤ))) /
            (1 / 2 - p ^ (-2 : ℤ) / (p ^ (-2 : ℤ) + (1 - p) ^ (-2 : ℤ)))) ∧
      (gridD (binGrid p) (1 / 2))⁻¹ = ENNReal.ofReal (2 * p ^ 2 - 2 * p + 1)) ∧
    (∀ (l ε ε' : ℝ), 0 < l → l < 1 → 0 < ε → 0 < ε' →
      ENNReal.ofReal (ε' / (ε' + ε)) ≤ (gridD (holeGrid ε ε' l) l)⁻¹) := by sorry

end PersuadeLearn
