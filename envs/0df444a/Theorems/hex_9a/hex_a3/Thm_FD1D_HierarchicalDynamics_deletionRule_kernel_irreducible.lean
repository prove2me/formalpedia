-- Prove2me | Theorems.hex_9a.hex_a3.Thm_FD1D_HierarchicalDynamics_deletionRule_kernel_irreducible
-- name    : FD1D.HierarchicalDynamics.deletionRule_kernel_irreducible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:01:59.282682+00:00
-- url     : https://prove2.me/theorems/9aa3d62e-e0d6-4d4c-a838-4c529fef845d
-- title:
--   Hierarchical Dynamics: deletion Rule kernel irreducible
-- statement:
--   Every fixed-total inventory is reachable from every other one under any
--   deletion rule that is strictly positive on occupied coordinates.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L213-L234
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L213-L234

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

theorem FD1D.HierarchicalDynamics.deletionRule_kernel_irreducible
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
    (R : DeletionRule ι m) :
    R.kernel.Irreducible := by sorry
