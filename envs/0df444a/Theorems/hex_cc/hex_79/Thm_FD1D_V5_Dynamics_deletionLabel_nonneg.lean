-- Prove2me | Theorems.hex_cc.hex_79.Thm_FD1D_V5_Dynamics_deletionLabel_nonneg
-- name    : FD1D.V5.Dynamics.deletionLabel_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:41.425578+00:00
-- url     : https://prove2.me/theorems/cc79e43e-a9eb-49a1-bfff-838ec35bf49d
-- title:
--   Dynamics: deletion Label nonneg
-- statement:
--   The Dynamics construction uses the deletion Label nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L365-L371
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L365-L371

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_da.hex_76.Thm_FD1D_HierarchicalDynamics_deletionLabel_nonneg

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.deletionLabel_nonneg
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    0 ≤ deletionLabel a x d v := by sorry
