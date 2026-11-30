-- Prove2me | Theorems.hex_be.hex_6a.Thm_GlobalTheory_SBInvSpan_rel_iff
-- name    : GlobalTheory.SBInvSpan.rel_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:01.485645+00:00
-- url     : https://prove2.me/theorems/be6afc03-438f-40ff-90ca-59ffd3ec66b7
-- title:
--   SBInv Span: rel iff
-- statement:
--   The SBInv Span construction uses the rel iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L196-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L196-L205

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
variable {m p : Type} [Fintype m] [DecidableEq m]
variable [Fintype p]

theorem GlobalTheory.SBInvSpan.rel_iff {t c : k} (ht : t ≠ 0) {X : Matrix m p k} {h : Matrix p p k}
    (hh : ∀ Y : Matrix m p k, (∃ (A : Matrix m m k) (B : Matrix m p k), (∀ i j, A i j ∈ 𝒪[k]) ∧
      (∀ i j, B i j ∈ 𝒪[k]) ∧ Y = A * X + c • B) ↔ ∀ i j, (Y * h) i j ∈ 𝒪[k]) (Y : Matrix m p k) :
    Rel t c X Y ↔ ∀ i j, (t⁻¹ • (Y * h - X * h)) i j ∈ 𝒪[k] := by sorry
