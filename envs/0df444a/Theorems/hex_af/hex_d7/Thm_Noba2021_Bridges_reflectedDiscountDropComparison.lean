-- Prove2me | Theorems.hex_af.hex_d7.Thm_Noba2021_Bridges_reflectedDiscountDropComparison
-- name    : Noba2021.Bridges.reflectedDiscountDropComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:55:03.615735+00:00
-- url     : https://prove2.me/theorems/afd7d3a0-7997-5542-b6c5-a0791c6ac3c1
-- title:
--   Unreflected lower-exit loss dominates the reflected discount drop
-- statement:
--   Separate the lower-before-upper event and compare with the larger-barrier competing exits.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.reflectedDiscountDropComparison (q : ℝ) (hq : 0 ≤ q)
    (Cx Cy Dx Dy Ua Ub Vb : WithTop ℝ≥0)
    (hD : Dx ≤ Dy) (hu : Ua ≤ Ub) (hv : Vb ≤ Ub)
    (hhit : Dx < Ua → Cx = Dx ∧ Cy ≤ Dy)
    (hmiss : ¬ Dx < Ua → Cx = Cy) :
    disc q Cx-disc q Cy ≤
      (if Dx < Ub then disc q Dx else 0)-(if Dy < Vb then disc q Dy else 0) := by sorry
