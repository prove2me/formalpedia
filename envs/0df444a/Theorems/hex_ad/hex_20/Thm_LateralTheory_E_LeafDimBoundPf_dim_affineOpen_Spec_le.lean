-- Prove2me | Theorems.hex_ad.hex_20.Thm_LateralTheory_E_LeafDimBoundPf_dim_affineOpen_Spec_le
-- name    : LateralTheory.E.LeafDimBoundPf.dim_affineOpen_Spec_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:37.534454+00:00
-- url     : https://prove2.me/theorems/ad20b10f-0e65-565e-9d5b-9ca33c1a8000
-- title:
--   Leaf Dim Bound Pf: dim affine Open Spec le
-- statement:
--   The Leaf Dim Bound Pf construction uses the dim affine Open Spec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimBoundPf.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimBoundPf.lean#L37-L40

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

theorem LateralTheory.E.LeafDimBoundPf.dim_affineOpen_Spec_le (A : CommRingCat.{0}) {U : (Spec A).Opens} (hU : IsAffineOpen U) :
    ringKrullDim Γ(Spec A, U) ≤ ringKrullDim A := by sorry
