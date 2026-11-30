-- Prove2me | Theorems.hex_a2.hex_43.Thm_GlobalTheory_SBInvSpan_exists_one_add_mem
-- name    : GlobalTheory.SBInvSpan.exists_one_add_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:21.432592+00:00
-- url     : https://prove2.me/theorems/a2436662-e26d-4883-9b79-fec7597a620e
-- title:
--   SBInv Span: exists one add mem
-- statement:
--   The SBInv Span construction uses the exists one add mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L119-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L119-L140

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

theorem GlobalTheory.SBInvSpan.exists_one_add_mem {n : Type} [Fintype n] [DecidableEq n] (K : Subgroup (GL n k))
    (hK : IsOpen (K : Set (GL n k))) :
    ∃ t : k, t ≠ 0 ∧ valuation k t < 1 ∧ ∀ A : Matrix n n k, (∀ i j, A i j ∈ 𝒪[k]) →
      ∃ g ∈ K, (g : Matrix n n k) = 1 + t • A := by sorry
