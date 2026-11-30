-- Prove2me | Theorems.hex_67.hex_7c.Thm_LateralTheory_E_EtaleNeighbourhoodSystem_LeafSHNbSys_of
-- name    : LateralTheory.E.EtaleNeighbourhoodSystem.LeafSHNbSys_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:06:55.758694+00:00
-- url     : https://prove2.me/theorems/677cded5-3cc0-54e5-8ba2-36275fa86474
-- title:
--   Etale Neighbourhood System: Leaf SHNb Sys of
-- statement:
--   The Etale Neighbourhood System construction uses the Leaf SHNb Sys of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHNbSysOf.lean#L189-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHNbSysOf.lean#L189-L198

import Definitions.hex_fe.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSys
import Definitions.hex_ff.hex_62.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSysOf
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
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf LateralTheory.E.LeafInj0VPf LateralTheory.E.LeafSHPtPf LateralTheory.E.StrictHenselianNeighbourhood
open LateralTheory LateralTheory.E LateralTheory.E.EtaleNeighbourhoodSystem

theorem LateralTheory.E.EtaleNeighbourhoodSystem.LeafSHNbSys_of : LeafSHNbSys := by sorry
