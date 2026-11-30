-- Prove2me | Theorems.hex_b0.hex_39.Thm_LateralTheory_E_StrictHenselianNeighbourhood_LeafSHNb_of
-- name    : LateralTheory.E.StrictHenselianNeighbourhood.LeafSHNb_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:13.078252+00:00
-- url     : https://prove2.me/theorems/b039e7c4-9d0a-5c21-b2f5-10dd7043ddd8
-- title:
--   Strict Henselian Neighbourhood: Leaf SHNb of
-- statement:
--   The Strict Henselian Neighbourhood construction uses the Leaf SHNb of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHNbSys.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHNbSys.lean#L40-L55

import Definitions.hex_07.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHPtPf
import Definitions.hex_fe.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSys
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
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf LateralTheory.E.LeafInj0VPf LateralTheory.E.LeafSHPtPf
open LateralTheory LateralTheory.E LateralTheory.E.StrictHenselianNeighbourhood

theorem LateralTheory.E.StrictHenselianNeighbourhood.LeafSHNb_of (hS : LeafSHNbSys) (hL : LeafSHLoc) (hH : LeafSHHens) : LeafSHNb := by sorry
