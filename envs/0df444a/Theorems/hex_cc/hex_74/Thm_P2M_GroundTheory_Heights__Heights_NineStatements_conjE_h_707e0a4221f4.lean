-- Prove2me | Theorems.hex_cc.hex_74.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_conjE_h_707e0a4221f4
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_conjE_h_707e0a4221f4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:11:47.906658+00:00
-- url     : https://prove2.me/theorems/cc748f0d-2c54-4fe3-a3af-d0dd1ca09c7b
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements conj E h 707e0a4221f4: P2 M Ground Theory Heights  Heights Nine Statements conj E h 707e0a4221f4
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements conj E h 707e0a4221f4 construction uses the P2 M Ground Theory Heights  Heights Nine Statements conj E h 707e0a4221f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L30-L37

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_conjE_h_707e0a4221f4 (V : HermSpace E N) (x y : Fin N → E) : conjE E (V.h y x) = V.h x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«conjE_h» := P2M_GroundTheory_Heights__Heights_NineStatements_conjE_h_707e0a4221f4
