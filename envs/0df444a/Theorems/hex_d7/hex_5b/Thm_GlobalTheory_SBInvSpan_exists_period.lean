-- Prove2me | Theorems.hex_d7.hex_5b.Thm_GlobalTheory_SBInvSpan_exists_period
-- name    : GlobalTheory.SBInvSpan.exists_period
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:10.792276+00:00
-- url     : https://prove2.me/theorems/d75b4787-25a6-488c-8ebd-62278b7eb4ef
-- title:
--   SBInv Span: exists period
-- statement:
--   The SBInv Span construction uses the exists period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L66-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L66-L87

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SBInvSpan.exists_period {m p : Type} [Fintype m] [Fintype p] (φ : Matrix m p k → ℂ)
    (hφ : φ ∈ SB (Matrix m p k)) :
    ∃ s : k, s ≠ 0 ∧ ∀ Y B : Matrix m p k, (∀ i j, B i j ∈ 𝒪[k]) → φ (Y + s • B) = φ Y := by sorry
