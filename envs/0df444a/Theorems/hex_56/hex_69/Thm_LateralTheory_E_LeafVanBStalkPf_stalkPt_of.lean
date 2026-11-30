-- Prove2me | Theorems.hex_56.hex_69.Thm_LateralTheory_E_LeafVanBStalkPf_stalkPt_of
-- name    : LateralTheory.E.LeafVanBStalkPf.stalkPt_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:37.631143+00:00
-- url     : https://prove2.me/theorems/5669cd26-d82d-5806-a926-f137fd66ca26
-- title:
--   Leaf Van BStalk Pf: stalk Pt of
-- statement:
--   The Leaf Van BStalk Pf construction uses the stalk Pt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBStalkPf.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanBStalkPf.lean#L99-L108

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

theorem LateralTheory.E.LeafVanBStalkPf.stalkPt_of (hN : LeafSHSys) (hC : LeafSHCont) : LeafStalkPt := by sorry
