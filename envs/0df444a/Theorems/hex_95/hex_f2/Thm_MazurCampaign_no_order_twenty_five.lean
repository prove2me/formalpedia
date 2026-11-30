-- Prove2me | Theorems.hex_95.hex_f2.Thm_MazurCampaign_no_order_twenty_five
-- name    : MazurCampaign.no_order_twenty_five
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T08:33:21.597041+00:00
-- url     : https://prove2.me/theorems/95f255f8-5338-4764-9be5-eeb7ff2c686a
-- title:
--   No rational torsion of order twenty-five
-- statement:
--   For every elliptic curve $E/\mathbb Q$, no rational torsion point has exact order $25$: $$\forall P\in E(\mathbb Q)_{\mathrm{tors}},\quad\operatorname{ord}(P)\ne 25.$$ Ellipticity is the only curve hypothesis. This is an explicit remaining exclusion used by the full point-order classification in the Mazur mission.
-- source:
--   https://github.com/vilin97/MazurTheorem/blob/54d43d8dda8a6fcf069cc02a815f850d762c5c0c/MazurTorsion/Arithmetic/PointOrder.lean

import Mathlib
import Definitions.hex_de.hex_e7.Def_MazurCampaign_group_constraints

theorem MazurCampaign.no_order_twenty_five
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∀ x : MazurCampaign.RationalTorsion E, addOrderOf x ≠ 25 := by sorry
