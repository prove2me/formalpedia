-- Prove2me | Theorems.hex_8e.hex_77.Thm_GlobalTheory_SuperconnDiff_inv_at
-- name    : GlobalTheory.SuperconnDiff.inv_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:08:22.886558+00:00
-- url     : https://prove2.me/theorems/8e7755ba-71f3-58c2-8c20-ac2f6af6edf9
-- title:
--   Superconn Diff: inv at
-- statement:
--   The Superconn Diff construction uses the inv at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionDifferentiable.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionDifferentiable.lean#L66-L79

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnDiff
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

theorem GlobalTheory.SuperconnDiff.inv_at {ι : Type} [Fintype ι] [DecidableEq ι] {A : Y → Matrix ι ι ℂ} {y : Y}
    (h : ∀ a b, ContDiffAt ℝ ∞ (fun q => A q a b) y) (h0 : (A y).det ≠ 0) (a b : ι) :
    ContDiffAt ℝ ∞ (fun q => (A q)⁻¹ a b) y := by sorry
