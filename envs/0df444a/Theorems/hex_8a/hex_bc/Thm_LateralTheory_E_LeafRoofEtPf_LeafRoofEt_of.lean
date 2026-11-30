-- Prove2me | Theorems.hex_8a.hex_bc.Thm_LateralTheory_E_LeafRoofEtPf_LeafRoofEt_of
-- name    : LateralTheory.E.LeafRoofEtPf.LeafRoofEt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:34.251861+00:00
-- url     : https://prove2.me/theorems/8abc5f25-6131-5d8c-9b31-57f01c8a785c
-- title:
--   Leaf Roof Et Pf: Leaf Roof Et of
-- statement:
--   The Leaf Roof Et Pf construction uses the Leaf Roof Et of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofEtPf.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofEtPf.lean#L15-L23

import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
import Definitions.hex_cf.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofEtPf

theorem LateralTheory.E.LeafRoofEtPf.LeafRoofEt_of (h : LeafRoofEtP) : LateralTheory.E.LeafRoofPf.LeafRoofEt := by sorry
