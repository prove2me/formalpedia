-- Prove2me | Theorems.hex_ba.hex_cb.Thm_FD1D_V5_Dynamics_kernel_apply
-- name    : FD1D.V5.Dynamics.kernel_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:35:01.10125+00:00
-- url     : https://prove2.me/theorems/bacb3f68-5c48-4220-80b8-23b3722854da
-- title:
--   Dynamics: kernel apply
-- statement:
--   The Dynamics construction uses the kernel apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L67-L77
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L67-L77

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.HierarchicalDynamics.kernel_apply


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.kernel_apply
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x y : InventoryState (DyadicNode L) m) :
    kernel a ha hm x y =
      ∑ deleted, ∑ arrived,
        if InventoryState.move x deleted arrived = y then
          TreePolicy.deletionMass
              (aggregatedInventory x) a L deleted *
            (1 / Fintype.card (DyadicNode L) : ℝ)
        else 0 := by sorry

attribute [defeq] FD1D.V5.Dynamics.kernel_apply
