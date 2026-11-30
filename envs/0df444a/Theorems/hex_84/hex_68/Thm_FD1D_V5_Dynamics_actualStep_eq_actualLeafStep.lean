-- Prove2me | Theorems.hex_84.hex_68.Thm_FD1D_V5_Dynamics_actualStep_eq_actualLeafStep
-- name    : FD1D.V5.Dynamics.actualStep_eq_actualLeafStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:59:43.447291+00:00
-- url     : https://prove2.me/theorems/8468bb1a-7f8b-4071-9d04-2e1eb5ef43ce
-- title:
--   Dynamics: actual Step eq actual Leaf Step
-- statement:
--   Off the null demand boundary, the continuous-coordinate update is exactly
--   the corresponding leaf-conditioned update.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L314-L339
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L314-L339

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Theorems.hex_36.hex_b0.Thm_FD1D_DyadicMass_uniformArrival_mem_dyadicCell

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.actualStep_eq_actualLeafStep
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) (fallback : Fin m)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu0 : u ≠ 0)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    actualStep a C fallback u v hv =
      actualLeafStep C fallback
        ((stateDyadicMass a C.countState).selectedIndex u)
        (DyadicMass.uniformArrivalLeaf L v) v
        (DyadicMass.uniformArrival_mem_dyadicCell L hv) := by sorry
