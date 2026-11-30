-- Prove2me | Theorems.hex_c9.hex_d7.Thm_FD1D_V5_Dynamics_kernel_hasPositiveLoops
-- name    : FD1D.V5.Dynamics.kernel_hasPositiveLoops
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:10.125136+00:00
-- url     : https://prove2.me/theorems/c9d7c32b-4bf5-4552-aef4-ad065fba2756
-- title:
--   Dynamics: kernel has Positive Loops
-- statement:
--   The Dynamics construction uses the kernel has Positive Loops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L93-L96
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L93-L96

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_ea.hex_9a.Thm_FD1D_DeletionRule_kernel_hasPositiveLoops

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.kernel_hasPositiveLoops
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (kernel (L := L) a ha hm).HasPositiveLoops := by sorry
