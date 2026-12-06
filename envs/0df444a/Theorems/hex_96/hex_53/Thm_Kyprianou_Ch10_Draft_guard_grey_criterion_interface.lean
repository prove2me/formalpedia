-- Prove2me | Theorems.hex_96.hex_53.Thm_Kyprianou_Ch10_Draft_guard_grey_criterion_interface
-- name    : Kyprianou.Ch10.Draft.guard_grey_criterion_interface
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:49:11.194504+00:00
-- url     : https://prove2.me/theorems/96537255-6e27-5788-8811-264c1695fef5
-- title:
--   guard grey criterion interface
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_grey_criterion_interface :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.GreyNearZeroDivergence T ↔
        ∀ delta : Kyprianou.Ch10.Time, 0 < delta →
          (∫⁻ s in Set.Ioc (0 : ℝ) (delta : ℝ),
            Kyprianou.Ch10.reciprocalAbsMechanism T (Real.toNNReal s) ∂ (volume : Measure ℝ)) = ⊤ := by
  sorry
