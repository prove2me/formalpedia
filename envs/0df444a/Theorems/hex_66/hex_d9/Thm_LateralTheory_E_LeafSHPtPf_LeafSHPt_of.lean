-- Prove2me | Theorems.hex_66.hex_d9.Thm_LateralTheory_E_LeafSHPtPf_LeafSHPt_of
-- name    : LateralTheory.E.LeafSHPtPf.LeafSHPt_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:04.45599+00:00
-- url     : https://prove2.me/theorems/66d94365-fcdd-5a73-a7d5-d8903e0e15f1
-- title:
--   Leaf SHPt Pf: Leaf SHPt of
-- statement:
--   The Leaf SHPt Pf construction uses the Leaf SHPt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHPtPf.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHPtPf.lean#L51-L56

import Definitions.hex_ec.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_RelativeCohomologyForgetInjectiveDegreeZeroOfSub
import Definitions.hex_07.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHPtPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHPtPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf LateralTheory.E.LeafInj0VPf

theorem LateralTheory.E.LeafSHPtPf.LeafSHPt_of (hN : LeafSHNb) (hT : LeafSHTop) : LeafSHPt := by sorry
