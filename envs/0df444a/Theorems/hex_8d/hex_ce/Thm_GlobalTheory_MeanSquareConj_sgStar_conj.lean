-- Prove2me | Theorems.hex_8d.hex_ce.Thm_GlobalTheory_MeanSquareConj_sgStar_conj
-- name    : GlobalTheory.MeanSquareConj.sgStar_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:59:58.201132+00:00
-- url     : https://prove2.me/theorems/8dcee3bd-5224-44aa-ab7a-b9ebfe2598ec
-- title:
--   Mean Square Conj: sg Star conj
-- statement:
--   The Mean Square Conj construction uses the sg Star conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeanSquareEvenThetaConjugateLattice.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeanSquareEvenThetaConjugateLattice.lean#L60-L82

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_5a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarValueLeMeanSquareGenusOne
import Definitions.hex_33.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareEvenThetaConjugateLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.MeanSquareConj

theorem GlobalTheory.MeanSquareConj.sgStar_conj (Λ : AddSubgroup ℂ)
    (hΛ : ∃ w₁ w₂ : ℂ, LinearIndependent ℝ ![w₁, w₂] ∧ Λ = AddSubgroup.closure {w₁, w₂}) :
    sgStar (Λ.map (starRingEnd ℂ).toAddMonoidHom) =
      fun z => (starRingEnd ℂ) (sgStar Λ ((starRingEnd ℂ) z)) := by sorry
