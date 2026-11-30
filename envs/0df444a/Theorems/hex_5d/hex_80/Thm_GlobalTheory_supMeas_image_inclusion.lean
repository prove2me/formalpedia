-- Prove2me | Theorems.hex_5d.hex_80.Thm_GlobalTheory_supMeas_image_inclusion
-- name    : GlobalTheory.supMeas_image_inclusion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:22:51.462625+00:00
-- url     : https://prove2.me/theorems/5d80636c-d365-56ef-af61-ba46615c1242
-- title:
--   Global Theory: sup Meas image inclusion
-- statement:
--   The Global Theory construction uses the sup Meas image inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectMeasureRestrictionNormalPart.lean#L9-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectMeasureRestrictionNormalPart.lean#L9-L95

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectMeasureRestrictionNormalPart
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
open GlobalTheory

theorem GlobalTheory.supMeas_image_inclusion : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G), IsClosed (N : Set G) → (∀ h ∈ Q ⊔ N, ∃ n ∈ N, ∃ q ∈ Q, n * q = h) → ∀ [Countable Q] (νN : Measure N), (∀ n : N, MeasurePreserving (· * n) νN νN) → ∀ A : Set N, supMeas N Q νN (Subgroup.inclusion (le_sup_right : N ≤ Q ⊔ N) '' A) = νN A := by sorry
