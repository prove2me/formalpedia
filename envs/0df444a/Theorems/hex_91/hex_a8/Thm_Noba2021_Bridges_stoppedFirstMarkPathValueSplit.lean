-- Prove2me | Theorems.hex_91.hex_a8.Thm_Noba2021_Bridges_stoppedFirstMarkPathValueSplit
-- name    : Noba2021.Bridges.stoppedFirstMarkPathValueSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:38.987732+00:00
-- url     : https://prove2.me/theorems/91a8404d-0023-505a-8f90-e64c8f8a8a6b
-- title:
--   Split a discounted competing exit at a first mark
-- statement:
--   Split the selected exit payoff at the cut, including infinite cut and exit clocks.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory Set Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedFirstMarkPathValueSplit (p : ℝ≥0 → ℝ) (q a : ℝ)
    (hR : ∀ t, ContinuousWithinAt p (Ici t) t)
    (τ : WithTop ℝ≥0) (upperExit : Bool) :
    let U (f : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => f t) a ()
    let D (f : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => f t) 0 ()
    let s := τ.untopD 0
    let p' (t : ℝ≥0) := p (s+t)
    let E (f : ℝ≥0 → ℝ) :=
      if upperExit then (if U f < D f then disc q (U f) else 0)
      else (if D f < U f then disc q (D f) else 0)
    E p = (if min (U p) (D p) < τ then E p else 0)+
      (if τ ≤ min (U p) (D p) then disc q τ else 0)*E p' := by sorry
