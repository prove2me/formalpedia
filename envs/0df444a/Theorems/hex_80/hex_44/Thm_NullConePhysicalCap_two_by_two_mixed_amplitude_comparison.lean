-- Prove2me | Theorems.hex_80.hex_44.Thm_NullConePhysicalCap_two_by_two_mixed_amplitude_comparison
-- name    : NullConePhysicalCap.two_by_two_mixed_amplitude_comparison
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T23:02:15.824736+00:00
-- url     : https://prove2.me/theorems/80446eb6-d62c-4fd0-8c48-af796d6d0fd3
-- title:
--   $2\times2$ mixed-amplitude criterion at every cutoff
-- statement:
--   For two linearly independent prepared states, the cutoff-uniform quadratic-form comparison on their complex span is equivalent to two nonnegative diagonal entries and a nonnegative determinant for the Hermitian residual $B K_n+\varepsilon G-W$ at every cutoff $n$. The constants $B$ and $\varepsilon<m$ are common to all cutoffs.
-- source:
--   https://arxiv.org/html/2611.34924v1#A4.E48

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace NullConePhysicalCap

theorem two_by_two_mixed_amplitude_comparison
    {H K Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [MeasurableSpace Y]
    (C : H →L[ℂ] K) (q : Fin 2 → H) (independent : LinearIndependent ℂ q)
    (π : Measure Y) [IsProbabilityMeasure π] (v : ℕ → Y → H)
    (unit : ∀ n, ∀ᵐ y ∂π, ‖v n y‖ ≤ 1)
    (intK : ∀ n i j, Integrable
      (fun y => inner ℂ (q i) (v n y) * inner ℂ (v n y) (q j)) π)
    (intQ : ∀ n x, Integrable (fun y => ‖inner ℂ x (v n y)‖ ^ 2) π)
    {B ε m : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hεm : ε < m) :
    let R := fun (n : ℕ) (i j : Fin 2) =>
      (B : ℂ) * (∫ y, inner ℂ (q i) (v n y) * inner ℂ (v n y) (q j) ∂π) +
        (ε : ℂ) * inner ℂ (q i) (q j) - inner ℂ (C (q i)) (C (q j))
    (∀ n (a : Fin 2 → ℂ),
      let x := ∑ i, a i • q i
      ‖C x‖ ^ 2 ≤ B * (∫ y, ‖inner ℂ x (v n y)‖ ^ 2 ∂π) + ε * ‖x‖ ^ 2) ↔
    (∀ n, 0 ≤ (R n 0 0).re ∧ 0 ≤ (R n 1 1).re ∧
      ‖R n 0 1‖ ^ 2 ≤ (R n 0 0).re * (R n 1 1).re) := by sorry

end NullConePhysicalCap
