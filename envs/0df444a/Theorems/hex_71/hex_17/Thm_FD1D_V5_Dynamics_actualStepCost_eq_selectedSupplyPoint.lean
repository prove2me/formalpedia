-- Prove2me | Theorems.hex_71.hex_17.Thm_FD1D_V5_Dynamics_actualStepCost_eq_selectedSupplyPoint
-- name    : FD1D.V5.Dynamics.actualStepCost_eq_selectedSupplyPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:01:01.722881+00:00
-- url     : https://prove2.me/theorems/71175559-82a3-5108-88c7-5b283c8d9f0c
-- title:
--   Dynamics: actual Step Cost eq selected Supply Point
-- statement:
--   The Dynamics construction uses the actual Step Cost eq selected Supply Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L346-L352
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L346-L352

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.actualStepCost_eq_selectedSupplyPoint
    (a : ℝ) (C : SupplyConfiguration L m)
    (fallback : Fin m) (u : ℝ) :
    actualStepCost a C fallback u =
      |C.selectedSupplyPoint (stateDyadicMass a C.countState)
          fallback u - u| := by sorry
