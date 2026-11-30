-- Prove2me | Theorems.hex_9d.hex_7d.Thm_FD1D_HierarchicalDynamics_kernel_irreducible
-- name    : FD1D.HierarchicalDynamics.kernel_irreducible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:13:50.323566+00:00
-- url     : https://prove2.me/theorems/9d7dd1b3-749e-44e5-a5d8-37d4e98c9aa8
-- title:
--   Hierarchical Dynamics: kernel irreducible
-- statement:
--   The hierarchical fixed-total count chain is irreducible.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L245-L248
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L245-L248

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

theorem FD1D.HierarchicalDynamics.kernel_irreducible
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (kernel (L := L) a ha hm).Irreducible := by sorry
