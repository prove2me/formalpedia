-- Prove2me | Theorems.hex_a5.hex_55.Thm_GlobalTheory_SuperconnDiff_differentiableAt_d10_comp_of_differentiableAt
-- name    : GlobalTheory.SuperconnDiff.differentiableAt_d10_comp_of_differentiableAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:08:19.429287+00:00
-- url     : https://prove2.me/theorems/a555e6d0-1c77-52cd-8d28-326be26ef074
-- title:
--   Superconn Diff: differentiable At d10 comp of differentiable At
-- statement:
--   The Superconn Diff construction uses the differentiable At d10 comp of differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionDifferentiable.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionDifferentiable.lean#L53-L59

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

theorem GlobalTheory.SuperconnDiff.differentiableAt_d10_comp_of_differentiableAt {f : V → W} {p v : Y → V} {y : Y} (hf : DifferentiableAt ℝ (fderiv ℝ f) (p y))
    (hp : DifferentiableAt ℝ p y) (hv : DifferentiableAt ℝ v y) :
    DifferentiableAt ℝ (fun q => d10 f (p q) (v q)) y := by sorry
