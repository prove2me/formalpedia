-- Prove2me | Theorems.hex_63.hex_66.Thm_LateralTheory_E_LeafDimBoundPf_LeafDimBound_of
-- name    : LateralTheory.E.LeafDimBoundPf.LeafDimBound_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:51:25.930559+00:00
-- url     : https://prove2.me/theorems/636613b2-e0fa-597a-9ed5-17a3a0dbd07a
-- title:
--   Leaf Dim Bound Pf: Leaf Dim Bound of
-- statement:
--   The Leaf Dim Bound Pf construction uses the Leaf Dim Bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimBoundPf.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimBoundPf.lean#L42-L56

import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_ae.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_LeafDimBoundPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafDimBoundPf

theorem LateralTheory.E.LeafDimBoundPf.LeafDimBound_of : LateralTheory.E.LeafDescendVCut.LeafDimBound := by sorry
