-- Prove2me | Theorems.hex_55.hex_69.Thm_Kyprianou_Ch06_Bridges_compoundPoissonIndistinguishable
-- name    : Kyprianou.Ch06.Bridges.compoundPoissonIndistinguishable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:05:38.996891+00:00
-- url     : https://prove2.me/theorems/55693685-ae2d-5104-8e9e-f7a13b823643
-- title:
--   compoundPoissonIndistinguishable
-- statement:
--   The same-space compound Poisson representation survives an indistinguishable modification of the sample path.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.compoundPoissonIndistinguishable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : NNReal → Ω → ℝ) (h : ∀ᵐ w ∂P, ∀ t, X t w = Y t w) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P X ↔
      Kyprianou.Ch06.IsCompoundPoissonProcess P Y  := by
  sorry
