-- Prove2me | Theorems.hex_ab.hex_db.Thm_lintegral_posSimplexFin_comp_sum
-- name    : lintegral_posSimplexFin_comp_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:32.865625+00:00
-- url     : https://prove2.me/theorems/abdbc4a1-20c4-4db8-bdc1-5e635c00a3b7
-- title:
--   lintegral pos Simplex Fin comp sum: lintegral pos Simplex Fin comp sum
-- statement:
--   Pushing the positive `Fin n`-simplex forward under the coordinate-sum map.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/SumIntegral.lean#L87-L212
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/SumIntegral.lean#L87-L212

module
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem lintegral_posSimplexFin_comp_sum (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ x in posSimplexFin n r, g (∑ i, x i) =
      ∫⁻ s in Set.Icc (0 : ℝ) r,
        g s * (ENNReal.ofReal s ^ (n - 1) / Nat.factorial (n - 1)) := by sorry
