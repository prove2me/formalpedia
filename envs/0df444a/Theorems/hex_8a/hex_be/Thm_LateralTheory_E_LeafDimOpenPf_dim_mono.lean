-- Prove2me | Theorems.hex_8a.hex_be.Thm_LateralTheory_E_LeafDimOpenPf_dim_mono
-- name    : LateralTheory.E.LeafDimOpenPf.dim_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:53.44237+00:00
-- url     : https://prove2.me/theorems/8abe63ca-797e-50b3-b7f7-e75d55fffc36
-- title:
--   Leaf Dim Open Pf: dim mono
-- statement:
--   The Leaf Dim Open Pf construction uses the dim mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimOpenPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimOpenPf.lean#L8-L10

import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_31.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafDimOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory LateralTheory.E.E4 Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafDimOpenPf

theorem LateralTheory.E.LeafDimOpenPf.dim_mono {X : Type*} [TopologicalSpace X] {S T : Set X} (h : S ⊆ T) :
    topologicalKrullDim S ≤ topologicalKrullDim T := by sorry
