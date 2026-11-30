-- Prove2me | Theorems.hex_52.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_SliceWeightMassFinite_exists_bound_030440dce30c
-- name    : P2M_GroundTheory_Heights__Heights_SliceWeightMassFinite_exists_bound_030440dce30c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:34.412761+00:00
-- url     : https://prove2.me/theorems/521c6b19-63bd-55dd-b63b-0530cf58d6cd
-- title:
--   P2 M Ground Theory Heights  Heights Slice Weight Mass Finite exists bound 030440dce30c: P2 M Ground Theory Heights  Heights Slice Weight Mass Finite exists bound 030440dce30c
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Weight Mass Finite exists bound 030440dce30c construction uses the P2 M Ground Theory Heights  Heights Slice Weight Mass Finite exists bound 030440dce30c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceWeightMassFinite.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceWeightMassFinite.lean#L13-L23

import Mathlib
import Definitions.hex_ba.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceWeightMassFinite
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_66.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceWeightMassFinite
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_SliceWeightMassFinite_exists_bound_030440dce30c {n : ℕ} (a : (Fin n → ℂ) → ℝ)
    (hdeg : ∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → a (t • x) = a x) (ha : ContinuousOn a {x | x ≠ 0}) :
    ∃ M : ℝ, ∀ x : Fin n → ℂ, x ≠ 0 → |a x| ≤ M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceWeightMassFinite».«exists_bound» := P2M_GroundTheory_Heights__Heights_SliceWeightMassFinite_exists_bound_030440dce30c
