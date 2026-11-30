-- Prove2me | Theorems.hex_b1.hex_b9.Thm_GlobalTheory_SectionProjectionFormula_continuous_sec
-- name    : GlobalTheory.SectionProjectionFormula.continuous_sec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:51.813388+00:00
-- url     : https://prove2.me/theorems/b1b97710-33cc-42a7-83cb-b2de414aaf0e
-- title:
--   Section Projection Formula: continuous sec
-- statement:
--   The Section Projection Formula construction uses the continuous sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L76-L81

import Mathlib
import Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SectionProjectionFormula
variable {ι : Type} [Fintype ι] {A : Type} {B : ι → Type} {G : Type}
  [Group G] [Group A] [∀ i, Group (B i)]

theorem GlobalTheory.SectionProjectionFormula.continuous_sec [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A]
    [∀ i, TopologicalSpace (B i)] (jA : A → G) (jB : (i : ι) → B i → G) (hA : Continuous jA)
    (hB : ∀ i, Continuous (jB i)) : Continuous (sec jA jB) := by sorry
