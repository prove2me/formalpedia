-- Prove2me | Theorems.hex_da.hex_13.Thm_FD1D_V5_Dynamics_kernel_expectation_eq_delete_arrive
-- name    : FD1D.V5.Dynamics.kernel_expectation_eq_delete_arrive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:56.052659+00:00
-- url     : https://prove2.me/theorems/da13d55d-0402-5b9e-8be4-b7783b5479fb
-- title:
--   Dynamics: kernel expectation eq delete arrive
-- statement:
--   The Dynamics construction uses the kernel expectation eq delete arrive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L134-L169
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L134-L169

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_59.hex_60.Thm_FD1D_HierarchicalDynamics_kernel_expectation_eq_delete_arrive

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.kernel_expectation_eq_delete_arrive
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    (f : InventoryState (DyadicNode L) m → ℝ) :
    ∑ y, kernel a ha hm x y * f y =
      ∑ deleted, ∑ arrived,
        (deletionRule a ha hm).prob x deleted *
          (1 / Fintype.card (DyadicNode L) : ℝ) *
            f (InventoryState.move x deleted arrived) := by sorry
