-- Prove2me | Theorems.hex_9d.hex_f5.Thm_FD1D_HierarchicalDynamics_kernel_expected_globalPotentialChange
-- name    : FD1D.HierarchicalDynamics.kernel_expected_globalPotentialChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:58:40.133195+00:00
-- url     : https://prove2.me/theorems/9df5480a-86da-4d6f-bf71-1d9ed066c30d
-- title:
--   Hierarchical Dynamics: kernel expected global Potential Change
-- statement:
--   The Hierarchical Dynamics construction uses the kernel expected global Potential Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L656-L714
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L656-L714

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.kernel_expected_globalPotentialChange
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    ∑ y, kernel a ha hm x y *
        (statePotential a y - statePotential a x) =
      expectedGlobalPotentialChange L a
        (countLabel x) (deletionLabel a x) := by sorry
