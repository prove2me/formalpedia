-- Prove2me | Theorems.hex_9f.hex_67.Thm_FD1D_V5_Dynamics_statePotential_nonneg
-- name    : FD1D.V5.Dynamics.statePotential_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:08.555507+00:00
-- url     : https://prove2.me/theorems/9f67317b-d3af-5365-bbb3-6abc2f5fee0f
-- title:
--   Dynamics: state Potential nonneg
-- statement:
--   The Dynamics construction uses the state Potential nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L485-L489
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L485-L489

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_75.hex_38.Thm_FD1D_HierarchicalDynamics_statePotential_nonneg

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.statePotential_nonneg
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ statePotential a x := by sorry
