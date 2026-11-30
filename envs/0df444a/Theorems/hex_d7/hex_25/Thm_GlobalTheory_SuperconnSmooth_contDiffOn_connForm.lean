-- Prove2me | Theorems.hex_d7.hex_25.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_connForm
-- name    : GlobalTheory.SuperconnSmooth.contDiffOn_connForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:10:50.058011+00:00
-- url     : https://prove2.me/theorems/d7250d70-2bd7-58e6-9178-edce76953b46
-- title:
--   Superconn Smooth: cont Diff On conn Form
-- statement:
--   The Superconn Smooth construction uses the cont Diff On conn Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L125-L135

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.SuperconnSmooth.contDiffOn_connForm (hτ : IsPeriodMap B τ) (v : E) {σ : Pt E g → Ext (n + n + g)}
    (hσ : ContDiffOn ℝ ∞ σ (cov B g)) :
    ContDiffOn ℝ ∞ (fun P => connForm τ P.1 v (σ P)) (cov B g) := by sorry
