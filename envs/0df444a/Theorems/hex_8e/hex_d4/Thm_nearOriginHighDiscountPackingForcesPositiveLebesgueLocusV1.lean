-- Prove2me | Theorems.hex_8e.hex_d4.Thm_nearOriginHighDiscountPackingForcesPositiveLebesgueLocusV1
-- name    : nearOriginHighDiscountPackingForcesPositiveLebesgueLocusV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:51:59.354596+00:00
-- url     : https://prove2.me/theorems/8ed449bd-2c42-5dbd-99e4-f227981dcdae
-- title:
--   First-drop interval packing implies positive-volume point hitting
-- statement:
--   For a probability measure on the real line and a proposed measurable unit-discount point-hitting function with positive origin value, suppose the function is supermultiplicative and excludes an intermediate band near zero. If arbitrarily small high-discount landmarks give the stated lower and upper resolvent interval entrance estimates, then the strictly positive discount locus has positive Lebesgue measure. The proof uses disjoint interval packing up to the first discount drop, followed by normalized interval averaging.
-- source:
--   Bretagnolle (1971), Theorem 3, packing direction supporting Kyprianou 7.12.

import Mathlib
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
set_option autoImplicit false

theorem nearOriginHighDiscountPackingForcesPositiveLebesgueLocusV1
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (H : ℝ → ℝ≥0∞) (hHm : Measurable H) (hH1 : ∀ x, H x ≤ 1)
    (h00 : 0 < (H 0).toReal) (hAdd : ∀ x y, (H x).toReal * (H y).toReal ≤ (H (x+y)).toReal)
    (ε : ℝ) (hε : 0 < ε)
    (hGap : ∀ x : ℝ, x ≠ 0 → |x| < ε →
      3*((H 0).toReal)^2/8 ≤ (H x).toReal → (H 0).toReal/2 ≤ (H x).toReal)
    (s : ℕ → ℝ) (hs : ∀ n, s n ≠ 0) (hs1 : ∀ n, |s n| ≤ 6)
    (hh : ∀ n, 3*(H 0).toReal/4 ≤ (H (s n)).toReal)
    (hLower : ∀ r : ℝ, 0 < r → ∀ x : ℝ,
      H x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r)))
    (G : ℕ → ℝ → ℝ≥0∞) (hGm : ∀ n, Measurable (G n)) (hG1 : ∀ n x, G n x ≤ 1)
    (hGl : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (H x)))
    (hUpper : ∀ n, ∀ᵐ x ∂volume, let r := |s n|/6
      M (Icc (x-r) (x+r)) ≤ G n x * M (Icc (-(2*r)) (2*r))) :
    0 < volume {x | 0 < H x} := by sorry
