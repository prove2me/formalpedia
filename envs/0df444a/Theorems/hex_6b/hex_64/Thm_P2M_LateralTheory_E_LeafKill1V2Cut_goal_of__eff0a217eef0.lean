-- Prove2me | Theorems.hex_6b.hex_64.Thm_P2M_LateralTheory_E_LeafKill1V2Cut_goal_of__eff0a217eef0
-- name    : P2M_LateralTheory_E_LeafKill1V2Cut_goal_of__eff0a217eef0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:39:27.25213+00:00
-- url     : https://prove2.me/theorems/6b6441b9-9abc-5e5b-835c-1879550e9f12
-- title:
--   P2 M Lateral Theory E Leaf Kill1 V2 Cut goal of  eff0a217eef0: P2 M Lateral Theory E Leaf Kill1 V2 Cut goal of  eff0a217eef0
-- statement:
--   The P2 M Lateral Theory E Leaf Kill1 V2 Cut goal of  eff0a217eef0 construction uses the P2 M Lateral Theory E Leaf Kill1 V2 Cut goal of  eff0a217eef0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RTEqZeroOfPtA.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RTEqZeroOfPtA.lean#L50-L58

import Definitions.hex_17.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafKill1Of
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_60.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_RTEqZeroOfPtA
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafKill1V2Cut
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut

theorem P2M_LateralTheory_E_LeafKill1V2Cut_goal_of__eff0a217eef0 (hN : LateralTheory.E.SecondDegreeKilling.Nbhd.LeafKillNbhd) (hW : LateralTheory.E.SecondDegreeKilling.LeafPtW)
    (hV : LateralTheory.E.SecondDegreeKilling.LeafPtV) : LateralTheory.E.LeafDegCut.LeafKill1 := by sorry

alias «LateralTheory».«E».«LeafKill1V2Cut».«goal_of'» := P2M_LateralTheory_E_LeafKill1V2Cut_goal_of__eff0a217eef0
