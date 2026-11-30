-- Prove2me | Theorems.hex_91.hex_e2.Thm_GlobalTheory_HoloNormed_contDiffAt_two_real
-- name    : GlobalTheory.HoloNormed.contDiffAt_two_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:00:20.696999+00:00
-- url     : https://prove2.me/theorems/91e23c39-3bce-4f59-ae00-4d1bcc4f2a43
-- title:
--   Holo Normed: cont Diff At two real
-- statement:
--   The Holo Normed construction uses the cont Diff At two real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFderiv.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFderiv.lean#L59-L62

import Mathlib
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Set Filter
open scoped Topology ContDiff
open GlobalTheory GlobalTheory.HoloNormed

theorem GlobalTheory.HoloNormed.contDiffAt_two_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : DifferentiableOn ℂ f U) {z : E}
    (hz : z ∈ U) : ContDiffAt ℝ 2 f z := by sorry
