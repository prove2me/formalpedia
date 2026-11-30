-- Prove2me | Theorems.hex_97.hex_fa.Thm_FD1D_V5_Dynamics_kernel_irreducible
-- name    : FD1D.V5.Dynamics.kernel_irreducible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:37:55.725445+00:00
-- url     : https://prove2.me/theorems/97fa0482-db63-4b04-a378-73a23d29c340
-- title:
--   Dynamics: kernel irreducible
-- statement:
--   The Dynamics construction uses the kernel irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L87-L91
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L87-L91

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_9d.hex_7d.Thm_FD1D_HierarchicalDynamics_kernel_irreducible

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.kernel_irreducible
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (kernel (L := L) a ha hm).Irreducible := by sorry
