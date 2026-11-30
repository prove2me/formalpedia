-- Prove2me | Theorems.hex_d9.hex_fb.Thm_FD1D_HierarchicalDynamics_concrete_iterate_refreshedLaw_lawInvariant
-- name    : FD1D.HierarchicalDynamics.concrete_iterate_refreshedLaw_lawInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:14.622583+00:00
-- url     : https://prove2.me/theorems/d9fb1c6a-4ded-43aa-ad56-2dbe8a468c00
-- title:
--   Hierarchical Dynamics: concrete iterate refreshed Law law Invariant
-- statement:
--   Every iterate of the concrete kernel from the refreshed law is invariant
--   under a specified child swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L213-L236
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L213-L236

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics

theorem FD1D.HierarchicalDynamics.concrete_iterate_refreshedLaw_lawInvariant
    {L m : ℕ} (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (n : ℕ) (d : Fin L) (v : DyadicNode d.val) :
    FiniteKernel.LawInvariant
      ((kernel (L := L) (m := m) a ha hm).iterate n
        (refreshedLaw L m))
      (TreeSymmetry.inventorySwap d.isLt v) := by sorry
