-- Prove2me | Theorems.hex_65.hex_90.Thm_FD1D_V5_TreeSymmetry_deletionMass_leafSwapWithGap
-- name    : FD1D.V5.TreeSymmetry.deletionMass_leafSwapWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:01:15.08148+00:00
-- url     : https://prove2.me/theorems/6590f812-2a62-5c44-9a35-0dee371b0931
-- title:
--   Tree Symmetry: deletion Mass leaf Swap With Gap
-- statement:
--   The Tree Symmetry construction uses the deletion Mass leaf Swap With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L336-L347
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L336-L347

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.deletionMass_leafSwapWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    (w : DyadicNode L) :
    TreePolicy.deletionMass
        (Dynamics.aggregatedInventory
          (inventorySwapWithGap v r hlevel x)) a L
        (leafSwapWithGap v r hlevel w) =
      TreePolicy.deletionMass (Dynamics.aggregatedInventory x) a L w := by sorry
