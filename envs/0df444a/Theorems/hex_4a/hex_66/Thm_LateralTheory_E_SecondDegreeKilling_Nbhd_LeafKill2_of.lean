-- Prove2me | Theorems.hex_4a.hex_66.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_LeafKill2_of
-- name    : LateralTheory.E.SecondDegreeKilling.Nbhd.LeafKill2_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:37:42.501829+00:00
-- url     : https://prove2.me/theorems/4a6663ad-c338-5504-8121-a67243462d44
-- title:
--   Nbhd: Leaf Kill2 of
-- statement:
--   The Nbhd construction uses the Leaf Kill2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/LeafKill2Of.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/LeafKill2Of.lean#L62-L64

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Theorems.hex_a1.hex_a6.Thm_LateralTheory_E_SecondDegreeKilling_LeafKill2_of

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
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Nbhd
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Comp

theorem LateralTheory.E.SecondDegreeKilling.Nbhd.LeafKill2_of (hN : LeafKillNbhd) (hW : LateralTheory.E.SecondDegreeKilling.LeafPtW) (hV : LateralTheory.E.SecondDegreeKilling.LeafPtV) :
    LeafKill2 := by sorry
