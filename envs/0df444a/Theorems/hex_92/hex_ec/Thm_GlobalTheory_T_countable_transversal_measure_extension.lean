-- Prove2me | Theorems.hex_92.hex_ec.Thm_GlobalTheory_T_countable_transversal_measure_extension
-- name    : GlobalTheory.T.countable_transversal_measure_extension
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:52.640136+00:00
-- url     : https://prove2.me/theorems/92ec31f4-a429-56e3-a8fc-3e3921c14f76
-- title:
--   T: countable transversal measure extension
-- statement:
--   The T construction uses the countable transversal measure extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CountableTransversalMeasureExtensionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CountableTransversalMeasureExtensionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_50.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountableTransversalMeasureExtension
import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountableTransversalMeasureExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory.SupMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.countable_transversal_measure_extension : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q R : Subgroup G) [Countable R], IsClosed (N : Set G) → (∀ h ∈ Q ⊔ N, ∃ r ∈ R, r * h ∈ N) → ∀ (νN : Measure N) (ν : Measure ↥(Q ⊔ N)), (∀ A : Set N, ν (Subgroup.inclusion (le_sup_right : N ≤ Q ⊔ N) '' A) = νN A) → (∀ h : ↥(Q ⊔ N), MeasurePreserving (h * ·) ν ν) → ∀ E : Set N, IsFundamentalDomain (R.subgroupOf N) E νN → IsFundamentalDomain (R.subgroupOf (Q ⊔ N)) (Subgroup.inclusion (le_sup_right : N ≤ Q ⊔ N) '' E) ν := by sorry
