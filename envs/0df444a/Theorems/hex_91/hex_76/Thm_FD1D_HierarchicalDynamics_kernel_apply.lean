-- Prove2me | Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
-- name    : FD1D.HierarchicalDynamics.kernel_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:13:06.510499+00:00
-- url     : https://prove2.me/theorems/9176841b-77c4-58b2-9f0a-705268140c81
-- title:
--   Hierarchical Dynamics: kernel apply
-- statement:
--   The Hierarchical Dynamics construction uses the kernel apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L89-L99
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L89-L99

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
attribute [local simp] FD1D.DeletionRule.kernel_apply


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.kernel_apply
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x y : InventoryState (DyadicNode L) m) :
    kernel a ha hm x y =
      ∑ deleted, ∑ arrived,
        if InventoryState.move x deleted arrived = y then
          HierarchicalPolicy.deletionMass
              (aggregatedInventory x) a L deleted *
            (1 / Fintype.card (DyadicNode L) : ℝ)
        else 0 := by sorry

attribute [defeq] FD1D.HierarchicalDynamics.kernel_apply
