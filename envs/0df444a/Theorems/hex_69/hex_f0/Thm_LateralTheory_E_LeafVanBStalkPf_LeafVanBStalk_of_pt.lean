-- Prove2me | Theorems.hex_69.hex_f0.Thm_LateralTheory_E_LeafVanBStalkPf_LeafVanBStalk_of_pt
-- name    : LateralTheory.E.LeafVanBStalkPf.LeafVanBStalk_of_pt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:08.206242+00:00
-- url     : https://prove2.me/theorems/69f041cd-f93f-5a54-bdbc-a02a8abc2f61
-- title:
--   Leaf Van BStalk Pf: Leaf Van BStalk of pt
-- statement:
--   The Leaf Van BStalk Pf construction uses the Leaf Van BStalk of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBStalkPf.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBStalkPf.lean#L115-L117

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanBStalkPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVanBPf
attribute [instance] SHSys.cat SHSys.filt

theorem LateralTheory.E.LeafVanBStalkPf.LeafVanBStalk_of_pt (hP : LeafStalkPt) : LeafVanBStalk := by sorry
