-- Prove2me | Theorems.hex_59.hex_60.Thm_FD1D_HierarchicalDynamics_kernel_expectation_eq_delete_arrive
-- name    : FD1D.HierarchicalDynamics.kernel_expectation_eq_delete_arrive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:40:07.797089+00:00
-- url     : https://prove2.me/theorems/5960b2fc-c3ee-4748-a73d-90f49382f6c3
-- title:
--   Hierarchical Dynamics: kernel expectation eq delete arrive
-- statement:
--   The Hierarchical Dynamics construction uses the kernel expectation eq delete arrive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L513-L548
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L513-L548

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

theorem FD1D.HierarchicalDynamics.kernel_expectation_eq_delete_arrive
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    (f : InventoryState (DyadicNode L) m → ℝ) :
    ∑ y, kernel a ha hm x y * f y =
      ∑ deleted, ∑ arrived,
        (deletionRule a ha hm).prob x deleted *
          (1 / Fintype.card (DyadicNode L) : ℝ) *
            f (InventoryState.move x deleted arrived) := by sorry
