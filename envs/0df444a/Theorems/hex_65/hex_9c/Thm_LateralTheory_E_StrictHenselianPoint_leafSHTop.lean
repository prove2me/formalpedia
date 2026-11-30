-- Prove2me | Theorems.hex_65.hex_9c.Thm_LateralTheory_E_StrictHenselianPoint_leafSHTop
-- name    : LateralTheory.E.StrictHenselianPoint.leafSHTop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:12.205885+00:00
-- url     : https://prove2.me/theorems/659ca700-78e3-5277-8f49-ee76602bb660
-- title:
--   Strict Henselian Point: leaf SHTop
-- statement:
--   The Strict Henselian Point construction uses the leaf SHTop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHPtOf.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHPtOf.lean#L11-L34

import Definitions.hex_07.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHPtPf
import Definitions.hex_96.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHPtOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StrictHenselianPoint
open LateralTheory.E.E4 LateralTheory.E.LeafDegCut LateralTheory.E.LeafSHPtPf
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem LateralTheory.E.StrictHenselianPoint.leafSHTop : LeafSHTop := by sorry
