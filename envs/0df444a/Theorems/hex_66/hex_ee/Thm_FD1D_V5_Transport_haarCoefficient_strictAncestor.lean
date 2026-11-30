-- Prove2me | Theorems.hex_66.hex_ee.Thm_FD1D_V5_Transport_haarCoefficient_strictAncestor
-- name    : FD1D.V5.Transport.haarCoefficient_strictAncestor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:30:53.677781+00:00
-- url     : https://prove2.me/theorems/66eeb9d6-c337-4c62-80c7-a5a515329920
-- title:
--   Transport: haar Coefficient strict Ancestor
-- statement:
--   The Transport construction uses the haar Coefficient strict Ancestor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L375-L383
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L375-L383

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.haarCoefficient_strictAncestor
    (a : ℝ) (i j : CompleteHaarNode L)
    (hji : j.1.val < i.1.val)
    (x : InventoryState (DyadicNode L) m) :
    stateHaarCoefficient a
        (FD1D.TreeSymmetry.inventorySwap i.1.isLt i.2 x) j =
      stateHaarCoefficient a x j := by sorry
