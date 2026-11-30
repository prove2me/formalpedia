-- Prove2me | Theorems.hex_6c.hex_c6.Thm_GlobalTheory_SectionProjectionFormula_proj_apply
-- name    : GlobalTheory.SectionProjectionFormula.proj_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:05:03.523518+00:00
-- url     : https://prove2.me/theorems/6cc639e1-57c8-446e-98fb-fb73c2317dd5
-- title:
--   Section Projection Formula: proj apply
-- statement:
--   The Section Projection Formula construction uses the proj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L21-L22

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

theorem GlobalTheory.SectionProjectionFormula.proj_apply (πA : G →* A) (πB : (i : ι) → G →* B i) (x : G) :
    proj πA πB x = (πA x, fun i => πB i x) := by sorry
