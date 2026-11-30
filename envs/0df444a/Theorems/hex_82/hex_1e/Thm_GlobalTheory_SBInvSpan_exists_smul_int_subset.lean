-- Prove2me | Theorems.hex_82.hex_1e.Thm_GlobalTheory_SBInvSpan_exists_smul_int_subset
-- name    : GlobalTheory.SBInvSpan.exists_smul_int_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:54:47.804277+00:00
-- url     : https://prove2.me/theorems/821efd0f-d8b3-44c6-8128-7fd97d73366d
-- title:
--   SBInv Span: exists smul int subset
-- statement:
--   The SBInv Span construction uses the exists smul int subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L49-L64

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

theorem GlobalTheory.SBInvSpan.exists_smul_int_subset {m p : Type} [Fintype m] [Fintype p] {S : Set (Matrix m p k)}
    (hS : S ∈ 𝓝 (0 : Matrix m p k)) :
    ∃ c : k, c ≠ 0 ∧ valuation k c < 1 ∧ ∀ B : Matrix m p k, (∀ i j, B i j ∈ 𝒪[k]) → c • B ∈ S := by sorry
