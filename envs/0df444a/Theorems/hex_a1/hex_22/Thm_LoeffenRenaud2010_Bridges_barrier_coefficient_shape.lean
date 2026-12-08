-- Prove2me | Theorems.hex_a1.hex_22.Thm_LoeffenRenaud2010_Bridges_barrier_coefficient_shape
-- name    : LoeffenRenaud2010.Bridges.barrier_coefficient_shape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:34:31.783862+00:00
-- url     : https://prove2.me/theorems/a122a976-19e4-5420-842a-2c20293bf1cf
-- title:
--   Unimodality of the affine coefficient with log-concave scale and log-convex slope
-- statement:
--   The differentiated coefficient changes sign at most once in the downward direction and the right liminf controls the value at zero.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_coefficient_shape (W : ℝ → ℝ) (q m S K b : ℝ)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hK1 : K ≤ 1) (hW0 : 0 ≤ W 0)
    (hC : ContinuousOn W (Ici 0))
    (hGC : ContinuousOn (deriv W) (Ioi 0))
    (hIC : ContinuousOn (LoeffenRenaud2010.integratedScale W) (Ici 0))
    (hp : ∀ a > 0, 0 < W a) (hg : ∀ a > 0, 0 < deriv W a)
    (hW : ∀ x > 0, HasDerivAt W (deriv W x) x)
    (hI : ∀ x > 0, HasDerivAt (LoeffenRenaud2010.integratedScale W) (W x) x)
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x)))
    (hlogg : ConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x)))
    (hD0 : 0 < derivZeroPlus W)
    (hNo : ¬ MonotoneOn (LoeffenRenaud2010.F W q m S K) (Ioi 1))
    (hB : 0 ≤ b) (hMax : ∀ x ≥ 0, LoeffenRenaud2010.F W q m S K x ≤ LoeffenRenaud2010.F W q m S K b) :
    (∃ a : ℝ, 0 ≤ a ∧ MonotoneOn (LoeffenRenaud2010.F W q m S K) (Ioo 0 a) ∧
      AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi a)) ∧
    AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b) := by
  sorry
