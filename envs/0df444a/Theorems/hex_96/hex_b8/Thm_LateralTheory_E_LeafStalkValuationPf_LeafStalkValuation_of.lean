-- Prove2me | Theorems.hex_96.hex_b8.Thm_LateralTheory_E_LeafStalkValuationPf_LeafStalkValuation_of
-- name    : LateralTheory.E.LeafStalkValuationPf.LeafStalkValuation_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:35:23.123327+00:00
-- url     : https://prove2.me/theorems/96b8a3fb-36e5-51fd-aa8f-d7123b104850
-- title:
--   Leaf Stalk Valuation Pf: Leaf Stalk Valuation of
-- statement:
--   The Leaf Stalk Valuation Pf construction uses the Leaf Stalk Valuation of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkValuationPf.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkValuationPf.lean#L37-L42

import Definitions.hex_87.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtendCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_d8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormal
import Definitions.hex_d3.hex_08.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkValuationPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafStalkValuationPf

theorem LateralTheory.E.LeafStalkValuationPf.LeafStalkValuation_of : LateralTheory.E.LeafExtendCut.LeafStalkValuation := by sorry
