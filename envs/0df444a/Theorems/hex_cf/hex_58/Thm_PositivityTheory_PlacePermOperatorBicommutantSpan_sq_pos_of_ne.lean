-- Prove2me | Theorems.hex_cf.hex_58.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sq_pos_of_ne
-- name    : PositivityTheory.PlacePermOperatorBicommutantSpan.sq_pos_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:52:03.333678+00:00
-- url     : https://prove2.me/theorems/cf58f0e4-7097-4d43-9fa5-a1176921ca7a
-- title:
--   Place Perm Operator Bicommutant Span: sq pos of ne
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the sq pos of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/SqPosOfNe.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/SqPosOfNe.lean#L137-L145

import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_ThetaDilations_IsOpenCoset
import Definitions.hex_7c.hex_6c.Def_Development_WeilBound_CoreStatements_ThetaDilations_SqPosOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set Matrix
open scoped ENNReal ComplexConjugate MatrixGroups
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.CompanionTheory.SW.Core
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]
variable [TopologicalSpace R] [MeasurableSpace R] {ψ : AddChar R ℂ} {h : R} {B : Matrix ι ι R} {μ : Measure (ι → R)}
variable (H : NAQuad ψ h B μ)
include H

theorem PositivityTheory.PlacePermOperatorBicommutantSpan.sq_pos_of_ne {φ : (ι → R) → ℂ} (hφ : SB φ) (hne : φ ≠ 0) : ∫ u, ‖φ u‖ ^ 2 ∂μ ≠ 0 := by sorry
