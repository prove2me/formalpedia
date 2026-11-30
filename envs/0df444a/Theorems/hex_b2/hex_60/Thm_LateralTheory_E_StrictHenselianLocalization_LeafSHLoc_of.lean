-- Prove2me | Theorems.hex_b2.hex_60.Thm_LateralTheory_E_StrictHenselianLocalization_LeafSHLoc_of
-- name    : LateralTheory.E.StrictHenselianLocalization.LeafSHLoc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:06:54.011556+00:00
-- url     : https://prove2.me/theorems/b26034db-f091-5662-b7f6-e6b8f33fbdb6
-- title:
--   Strict Henselian Localization: Leaf SHLoc of
-- statement:
--   The Strict Henselian Localization construction uses the Leaf SHLoc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselianLocalization.lean#L78-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselianLocalization.lean#L78-L104

import Definitions.hex_fe.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSys
import Definitions.hex_2d.hex_f3.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselianLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf LateralTheory.E.LeafInj0VPf LateralTheory.E.LeafSHPtPf
open LateralTheory LateralTheory.E LateralTheory.E.StrictHenselianLocalization
open LateralTheory.E.StrictHenselianNeighbourhood

theorem LateralTheory.E.StrictHenselianLocalization.LeafSHLoc_of : LeafSHLoc := by sorry
