-- Prove2me | Theorems.hex_ba.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_scaleSpace_h_279f0bf4c8c8
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_scaleSpace_h_279f0bf4c8c8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:10:11.628162+00:00
-- url     : https://prove2.me/theorems/baf4ec06-7b60-57ee-ac9b-53e1953a329b
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements scale Space h 279f0bf4c8c8: P2 M Ground Theory Heights  Heights Nine Statements scale Space h 279f0bf4c8c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements scale Space h 279f0bf4c8c8 construction uses the P2 M Ground Theory Heights  Heights Nine Statements scale Space h 279f0bf4c8c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L49-L51

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_scaleSpace_h_279f0bf4c8c8 (V : HermSpace E N) (n : ℕ) (hn : 0 < n) (x y : Fin N → E) :
    (scaleSpace V n hn).h x y = n * V.h x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«scaleSpace_h» := P2M_GroundTheory_Heights__Heights_NineStatements_scaleSpace_h_279f0bf4c8c8
