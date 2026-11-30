-- Prove2me | Theorems.hex_d5.hex_8f.Thm_GlobalTheory_T_eq_zero_of_mem_aug_of_isEig_of_not_intertwine
-- name    : GlobalTheory.T.eq_zero_of_mem_aug_of_isEig_of_not_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:41.561103+00:00
-- url     : https://prove2.me/theorems/d58fe96b-261a-44b7-9b82-65274d2fe5b1
-- title:
--   T: eq zero of mem aug of is Eig of not intertwine
-- statement:
--   The T construction uses the eq zero of mem aug of is Eig of not intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigEqZeroOfMemAugOfNotIntertwineStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigEqZeroOfMemAugOfNotIntertwineStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fa.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigEqZeroOfMemAugOfNotIntertwine
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_9c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigEqZeroOfMemAugOfNotIntertwineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_mem_aug_of_isEig_of_not_intertwine : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (J N : Set G) (θ : G → ℂ), Datum J θ → Datum N (fun _ => 1) → (∀ y ∈ N, (y ∈ J ∧ θ y = 1) ∨ ∃ j ∈ J, y * j * y⁻¹ ∈ J ∧ θ j ≠ θ (y * j * y⁻¹)) → ∀ u ∈ aug π N (fun _ => 1), IsEig π J θ u → u = 0 := by sorry
