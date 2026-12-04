-- Prove2me | Theorems.hex_64.hex_17.Thm_rogozinFinitePassagePartitionV1
-- name    : rogozinFinitePassagePartitionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:32:14.382951+00:00
-- url     : https://prove2.me/theorems/64174e4a-42bf-5db8-b4d7-044801e206fc
-- title:
--   rogozinFinitePassagePartitionV1
-- statement:
--   Automatically extracted helper theorem rogozinFinitePassagePartitionV1 from oversized parent candidate 58080bc6e4be5a7dc5e00d56324c2b322846228f7af9c0ce6cf7237cd6dd1c50.
-- source:
--   candidate-decomposition:c115ae59-4461-5520-9378-7a01c0c84978:58080bc6e4be5a7dc5e00d56324c2b322846228f7af9c0ce6cf7237cd6dd1c50

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07
open Set Kyprianou.Ch07

theorem rogozinFinitePassagePartitionV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)

    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega))) :
    ∀ x y : ℝ, 0 < x → x < 1 →
      (P {w | let T := firstUpOfOne X x w
      T ≠ ⊤ ∧ x + X (T.untopD 0) w ≤ 1+y} = upperExitOvershootLaw P X x (Iic y) +
        P {w | let T := firstUpOfOne X x w
      firstDownOfZero X x w < T ∧ T ≠ ⊤ ∧
      x + X (T.untopD 0) w ≤ 1+y}) ∧
      (P {w | let T := firstDownOfZero X x w
      T ≠ ⊤ ∧ -(x + X (T.untopD 0) w) ≤ y} = lowerExitOvershootLaw P X x (Iic y) +
        P {w | let T := firstDownOfZero X x w
      firstUpOfOne X x w < T ∧ T ≠ ⊤ ∧
      -(x + X (T.untopD 0) w) ≤ y}) := by sorry
