-- Prove2me | Theorems.hex_c8.hex_e8.Thm_LateralTheory_E_LeafDimBoundPf_dim_le_of_stdSmooth1
-- name    : LateralTheory.E.LeafDimBoundPf.dim_le_of_stdSmooth1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:51:37.831143+00:00
-- url     : https://prove2.me/theorems/c8e8ffb7-9d69-5d8b-a2b3-e2b862ef9368
-- title:
--   Leaf Dim Bound Pf: dim le of std Smooth1
-- statement:
--   The Leaf Dim Bound Pf construction uses the dim le of std Smooth1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimBoundPf.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDimBoundPf.lean#L21-L28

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

theorem LateralTheory.E.LeafDimBoundPf.dim_le_of_stdSmooth1 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 R S] : ringKrullDim S ≤ ringKrullDim R + 1 := by sorry
