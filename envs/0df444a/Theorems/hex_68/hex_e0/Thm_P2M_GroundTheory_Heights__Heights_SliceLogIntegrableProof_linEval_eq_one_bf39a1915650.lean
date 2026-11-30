-- Prove2me | Theorems.hex_68.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_linEval_eq_one_bf39a1915650
-- name    : P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_linEval_eq_one_bf39a1915650
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:32.528372+00:00
-- url     : https://prove2.me/theorems/68e079ea-bc8e-5197-98fd-92b79cdb0abb
-- title:
--   P2 M Ground Theory Heights  Heights Slice Log Integrable Proof lin Eval eq one bf39a1915650: P2 M Ground Theory Heights  Heights Slice Log Integrable Proof lin Eval eq one bf39a1915650
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Log Integrable Proof lin Eval eq one bf39a1915650 construction uses the P2 M Ground Theory Heights  Heights Slice Log Integrable Proof lin Eval eq one bf39a1915650 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLogIntegrable.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLogIntegrable.lean#L19-L24

import Mathlib
import Definitions.hex_47.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFsLogIntegrable
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_9a.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLogIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets Filter
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLogIntegrableProof
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_linEval_eq_one_bf39a1915650 {J : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ x : Fin n → ℂ}
    (hx : x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1})) : linEval ℓ x = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLogIntegrableProof».«linEval_eq_one» := P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_linEval_eq_one_bf39a1915650
