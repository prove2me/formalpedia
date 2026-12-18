-- Prove2me | Theorems.hex_c7.hex_3a.Thm_GlobalTheory_LocalHeart_mem_ring_of_ord
-- name    : GlobalTheory.LocalHeart.mem_ring_of_ord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:55:32.065051+00:00
-- url     : https://prove2.me/theorems/c73af4e4-1ab7-5be7-8f19-9286c6ce7007
-- title:
--   Local Heart: mem ring of ord
-- statement:
--   The Local Heart construction uses the mem ring of ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngehrnSiuNotKltAtSeveralPoints.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AngehrnSiuNotKltAtSeveralPoints.lean#L57-L61

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainTensorComplex
import Definitions.hex_32.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormaliseAtSmoothPoint
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountKernelNonzero
import Definitions.hex_0d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDominatingVarietyPointNoTrBasis
import Definitions.hex_1a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFractionRingOfIsLocModel
import Definitions.hex_c6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFractionRingOfInjective
import Definitions.hex_93.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrBasis
import Definitions.hex_4f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceWeightedOverPlace
import Definitions.hex_55.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngehrnSiuNotKltAtSeveralPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.LocalHeart

theorem GlobalTheory.LocalHeart.mem_ring_of_ord {K' : Type} [Field K'] {c : ℂ →+* K'} (V : Place c) {f : K'}
    (h : f ≠ 0 → V.ord f = 0) : f ∈ V.ring := by sorry
