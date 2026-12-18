-- Prove2me | Theorems.hex_aa.hex_a8.Thm_GlobalTheory_PairStep_sum_Icc_le_sum_Icc_one
-- name    : GlobalTheory.PairStep.sum_Icc_le_sum_Icc_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T03:20:26.659311+00:00
-- url     : https://prove2.me/theorems/aaa8f81e-4964-5998-83c0-855d2dbcda89
-- title:
--   Pair Step: sum Icc le sum Icc one
-- statement:
--   The Pair Step construction uses the sum Icc le sum Icc one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPointInductionKltPairSeparation.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPointInductionKltPairSeparation.lean#L27-L30

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_9f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QWeilZeroCartier
import Definitions.hex_95.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopologicalKrullDimClosurePointLeStatement
import Definitions.hex_9b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPointInductionStepLogCanonicalStatement
import Definitions.hex_74.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LcCutTwoClosedPointsOneCentreStatement
import Definitions.hex_8d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPointInductionKltPairSeparation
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
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
open GlobalTheory GlobalTheory.PairStep

theorem GlobalTheory.PairStep.sum_Icc_le_sum_Icc_one (h : ℕ → ℚ) (ε : ℚ) (hpos : ∀ e, 0 < h e + ε) (n j : ℕ) :
    ∑ e ∈ Finset.Icc (j + 1) n, (h e + ε) ≤ ∑ e ∈ Finset.Icc 1 n, (h e + ε) := by sorry
