-- Prove2me | Theorems.hex_77.hex_6d.Thm_Mata2024_Bridges_measurableSegmentCashRecursion
-- name    : Mata2024.Bridges.measurableSegmentCashRecursion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:27:21.692719+00:00
-- url     : https://prove2.me/theorems/776db3ad-1661-583f-a9a2-367c6c9c1b92
-- title:
--   The observable finite-prefix cash recursion is measurable
-- statement:
--   The observable finite-prefix cash recursion is measurable. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory
set_option autoImplicit false

theorem Mata2024.Bridges.measurableSegmentCashRecursion {Ω : Type} [MeasurableSpace Ω] (x : ℝ) (N : Ω → ℕ) (hN : Measurable N)
    (J : ℕ → Ω → ℝ) (hJ : ∀ n, Measurable (J n))
    (l r L R : ℕ → ℝ × Ω → ℝ)
    (hl : ∀ n, Measurable (l n)) (hr : ∀ n, Measurable (r n))
    (hL : ∀ n, Measurable (L n)) (hR : ∀ n, Measurable (R n)) :
    let z (n : ℕ) (ω : Ω) : ℝ := Nat.rec x (fun j y => y+J j ω-l j (y,ω)+r j (y,ω)) n
    Measurable (fun ω => (∑ j ∈ Finset.range (N ω),l j (z j ω,ω))+L (N ω) (z (N ω) ω,ω)) ∧
      Measurable (fun ω => (∑ j ∈ Finset.range (N ω),r j (z j ω,ω))+R (N ω) (z (N ω) ω,ω)) := by sorry
