-- Prove2me | Theorems.hex_bb.hex_65.Thm_LateralTheory_E_NeighbourhoodKilling_goal_of
-- name    : LateralTheory.E.NeighbourhoodKilling.goal_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:39:28.97485+00:00
-- url     : https://prove2.me/theorems/bb659109-36e7-5f82-94c9-33b999d03bb7
-- title:
--   Neighbourhood Killing: goal of
-- statement:
--   The Neighbourhood Killing construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NeighbourhoodKilling.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NeighbourhoodKilling.lean#L61-L65

import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_ae.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPf
import Definitions.hex_3a.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_NeighbourhoodKilling
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_ca.hex_92.Thm_LateralTheory_E_EtaleTopologySheaves_goal_of
import Theorems.hex_e3.hex_ba.Thm_LateralTheory_E_H1MultiplicativeGroup_goal_of
import Theorems.hex_b0.hex_bd.Thm_LateralTheory_E_LeafDegCut_goal_of
import Theorems.hex_2c.hex_99.Thm_LateralTheory_E_LeafDescCut_goal_of
import Theorems.hex_f3.hex_a3.Thm_LateralTheory_E_LeafGhostCut_goal_of
import Theorems.hex_29.hex_b3.Thm_LateralTheory_E_LeafGhostRelCut_goal_of
import Theorems.hex_55.hex_9e.Thm_LateralTheory_E_LeafKumCut_goal_of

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
open LateralTheory LateralTheory.E LateralTheory.E.NeighbourhoodKilling
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Nbhd

theorem LateralTheory.E.NeighbourhoodKilling.goal_of (hF : PairFive) (_hO : ObsExact) (_hN : ObsNat) (hB : Bridge) : LeafKillNbhd := by sorry
