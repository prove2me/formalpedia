-- Prove2me | Theorems.hex_6f.hex_90.Thm_FD1D_V5_Dynamics_integral_actualStepSquaredCost_eq_expected
-- name    : FD1D.V5.Dynamics.integral_actualStepSquaredCost_eq_expected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:05:55.892471+00:00
-- url     : https://prove2.me/theorems/6f90731d-8b37-56ca-a318-1a5df2ce1a22
-- title:
--   Dynamics: integral actual Step Squared Cost eq expected
-- statement:
--   The Dynamics construction uses the integral actual Step Squared Cost eq expected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L375-L380
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L375-L380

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

theorem FD1D.V5.Dynamics.integral_actualStepSquaredCost_eq_expected
    (a : ℝ) (C : SupplyConfiguration L m) (fallback : Fin m) :
    ∫ u in Icc (0 : ℝ) 1, actualStepSquaredCost a C fallback u =
      Transport.expectedActualSquaredDistance C
        (stateDyadicMass a C.countState) fallback := by sorry
