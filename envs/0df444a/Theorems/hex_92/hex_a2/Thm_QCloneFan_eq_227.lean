-- Prove2me | Theorems.hex_92.hex_a2.Thm_QCloneFan_eq_227
-- name    : QCloneFan.eq_227
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:25.978319+00:00
-- url     : https://prove2.me/theorems/92a2b19e-2a66-5f5e-8960-1609df471f80
-- title:
--   Eqs. (225)-(227) — two-MUB cloner: F_E = v′² + (d−1)x′² and the Bob–Eve trade-off (227)
-- statement:
--   For prime `d` and real `v, x, y`, the amplitude matrix (219) (`v` at `(0,0)`, `x` on the rest of the first row and column, `y` elsewhere) has Fourier transform (223) of the same form with (226) `x′ = [v + (d−2)x + (1−d)y]/d`, `y′ = (v − 2x + y)/d`, `v′ = [v + 2(d−1)x + (d−1)²y]/d`, so Eve's fidelity on a basis state is `Σ_n |b_{0,n}|² = F_E = v′² + (d−1)x′²` (225); and for every Bob fidelity `F = v² + (d−1)x² ∈ [0, 1]` (220) the maximum of `F_E` under the normalization `v² + 2(d−1)x² + (d−1)²y² = 1` is (227) `F/d + (d−1)(1−F)/d + (2/d)√((d−1)F(1−F))`.
--
--   Differences from the source:
--   - reading: "maximize Eve's fidelity F_E under a given value of Bob's fidelity F" → IsGreatest of F_E over the normalized (v, x, y) with v² + (d−1)x² = F, for every F ∈ [0, 1]; reason: the range of F is not stated; the formula is the maximum on all of [0, 1] (numerical check d = 2, 3, 5)
--   - encoding: Eve's fidelity (225) → Σ_n |b_{0,n}|² = v′² + (d−1)x′²; reason: the analogue of (217) for ρ_E of (224)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.I, Eqs. (225)-(227), p. 50

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.I, Eqs. (219)-(227)** (arXiv:1301.2956v4, pp. 49-50; two-MUB cloner). For prime `d`
and real `v, x, y`, the amplitude matrix (219) (`v` at `(0,0)`, `x` on the rest of the first row and
column, `y` elsewhere) has Fourier transform (223) of the same form with (226)
`x′ = [v + (d−2)x + (1−d)y]/d`, `y′ = (v − 2x + y)/d`, `v′ = [v + 2(d−1)x + (d−1)²y]/d`, so Eve's
fidelity on a basis state is `Σ_n |b_{0,n}|² = F_E = v′² + (d−1)x′²` (225); and for every Bob fidelity
`F = v² + (d−1)x² ∈ [0, 1]` (220) the maximum of `F_E` under the normalization
`v² + 2(d−1)x² + (d−1)²y² = 1` is (227) `F/d + (d−1)(1−F)/d + (2/d)√((d−1)F(1−F))`. -/
theorem eq_227 (d : ℕ) (hd : d.Prime) :
    haveI : NeZero d := ⟨hd.ne_zero⟩
    let xp : ℝ → ℝ → ℝ → ℝ := fun v x y => (v + (d - 2) * x + (1 - d) * y) / d
    let yp : ℝ → ℝ → ℝ → ℝ := fun v x y => (v - 2 * x + y) / d
    let vp : ℝ → ℝ → ℝ → ℝ := fun v x y => (v + 2 * (d - 1) * x + (d - 1) ^ 2 * y) / d
    let FE : ℝ → ℝ → ℝ → ℝ := fun v x y => vp v x y ^ 2 + (d - 1) * xp v x y ^ 2
    let amat : ℝ → ℝ → ℝ → Fin d → Fin d → ℂ := fun v x y m n =>
      if m = 0 ∧ n = 0 then (v : ℂ) else if m = 0 ∨ n = 0 then (x : ℂ) else (y : ℂ)
    let bmat : (Fin d → Fin d → ℂ) → Fin d → Fin d → ℂ := fun a m n =>
      (1 / d : ℂ) * ∑ m' : Fin d, ∑ n' : Fin d,
        omega d ^ ((n : ℤ) * (m' : ℤ) - (m : ℤ) * (n' : ℤ)) * a m' n'
    (∀ (v x y : ℝ) (m n : Fin d), bmat (amat v x y) m n =
      if m = 0 ∧ n = 0 then (vp v x y : ℂ) else if m = 0 ∨ n = 0 then (xp v x y : ℂ)
      else (yp v x y : ℂ)) ∧
    (∀ v x y : ℝ, ∑ n, ‖bmat (amat v x y) 0 n‖ ^ 2 = FE v x y) ∧
    ∀ F : ℝ, 0 ≤ F → F ≤ 1 →
      IsGreatest {z | ∃ v x y : ℝ, v ^ 2 + 2 * (d - 1) * x ^ 2 + (d - 1) ^ 2 * y ^ 2 = 1 ∧
          v ^ 2 + (d - 1) * x ^ 2 = F ∧ z = FE v x y}
        (F / d + (d - 1) * (1 - F) / d + 2 / d * Real.sqrt ((d - 1) * F * (1 - F))) := by sorry

end QCloneFan
