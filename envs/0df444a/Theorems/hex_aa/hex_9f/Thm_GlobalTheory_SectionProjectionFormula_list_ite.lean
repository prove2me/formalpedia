-- Prove2me | Theorems.hex_aa.hex_9f.Thm_GlobalTheory_SectionProjectionFormula_list_ite
-- name    : GlobalTheory.SectionProjectionFormula.list_ite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:56.292606+00:00
-- url     : https://prove2.me/theorems/aa9f3afa-d3ef-527d-ac2f-8ce3cd3c68ca
-- title:
--   Section Projection Formula: list ite
-- statement:
--   The Section Projection Formula construction uses the list ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L30-L39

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

theorem GlobalTheory.SectionProjectionFormula.list_ite {X M : Type} [Monoid M] [DecidableEq X] (l : List X) (hl : l.Nodup) (j : X) (c : M) :
    (l.map (fun i => if i = j then c else 1)).prod = if j ∈ l then c else 1 := by sorry
