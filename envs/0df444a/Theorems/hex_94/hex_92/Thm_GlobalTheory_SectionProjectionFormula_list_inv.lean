-- Prove2me | Theorems.hex_94.hex_92.Thm_GlobalTheory_SectionProjectionFormula_list_inv
-- name    : GlobalTheory.SectionProjectionFormula.list_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:50.147063+00:00
-- url     : https://prove2.me/theorems/9492b57d-44e5-5916-8bc8-1a40820d7f8b
-- title:
--   Section Projection Formula: list inv
-- statement:
--   The Section Projection Formula construction uses the list inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L24-L28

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

theorem GlobalTheory.SectionProjectionFormula.list_inv {X : Type} (l : List X) (φ : X → G) (R : G → ℂ)
    (h : ∀ a x, R (φ a * x) = R x) (x : G) : R ((l.map φ).prod * x) = R x := by sorry
