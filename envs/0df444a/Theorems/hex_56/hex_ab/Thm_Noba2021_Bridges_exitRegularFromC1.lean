-- Prove2me | Theorems.hex_56.hex_ab.Thm_Noba2021_Bridges_exitRegularFromC1
-- name    : Noba2021.Bridges.exitRegularFromC1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:50:48.95805+00:00
-- url     : https://prove2.me/theorems/56ab7a7d-5483-5513-9137-6f51f00781cf
-- title:
--   Interior C1 two-sided exits imply Noba's exact exit regularity
-- statement:
--   Apply the C1 density construction to both transforms and restrict the continuity claim to the open interval.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_07.hex_76.Thm_Noba2021_Bridges_continuousDerivativeDensity
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exitRegularFromC1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (q : ℝ)
    (hC : ∀ a > 0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧
                    ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a)) : ExitRegular M q := by sorry
