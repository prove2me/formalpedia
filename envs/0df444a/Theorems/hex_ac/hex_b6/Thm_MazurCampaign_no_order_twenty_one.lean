-- Prove2me | Theorems.hex_ac.hex_b6.Thm_MazurCampaign_no_order_twenty_one
-- name    : MazurCampaign.no_order_twenty_one
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T09:27:30.416767+00:00
-- url     : https://prove2.me/theorems/acb6319f-f8e7-4039-ae8e-639149887b27
-- title:
--   No rational torsion of order 21
-- statement:
--   For every elliptic curve $E/\mathbb Q$, no rational torsion point has exact order $21$: $$\forall P\in E(\mathbb Q)_{\mathrm{tors}},\quad\operatorname{ord}(P)\ne 21.$$ Ellipticity is the only curve hypothesis. This is one of the nine unconditional composite-order exclusions established in the MazurTheorem WIP; its exact transfer contract remains open on this platform until a checked proof is accepted.
-- source:
--   https://github.com/vilin97/MazurTheorem/blob/54d43d8dda8a6fcf069cc02a815f850d762c5c0c/MazurTorsion/Kubert/OrderTwentyOne.lean

import Mathlib
import Definitions.hex_de.hex_e7.Def_MazurCampaign_group_constraints

theorem MazurCampaign.no_order_twenty_one
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∀ x : MazurCampaign.RationalTorsion E, addOrderOf x ≠ 21 := by sorry
