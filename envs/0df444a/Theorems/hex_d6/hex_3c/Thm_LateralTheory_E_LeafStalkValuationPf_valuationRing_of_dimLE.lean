-- Prove2me | Theorems.hex_d6.hex_3c.Thm_LateralTheory_E_LeafStalkValuationPf_valuationRing_of_dimLE
-- name    : LateralTheory.E.LeafStalkValuationPf.valuationRing_of_dimLE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:34:11.181485+00:00
-- url     : https://prove2.me/theorems/d63ca12f-4120-5298-857a-ebdf8ba6b655
-- title:
--   Leaf Stalk Valuation Pf: valuation Ring of dim LE
-- statement:
--   The Leaf Stalk Valuation Pf construction uses the valuation Ring of dim LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkValuationPf.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkValuationPf.lean#L11-L22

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

theorem LateralTheory.E.LeafStalkValuationPf.valuationRing_of_dimLE (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [IsIntegrallyClosed R] (hd : ringKrullDim R ≤ 1) : ValuationRing R := by sorry
