-- Prove2me | Theorems.hex_75.hex_34.Thm_GlobalTheory_ChernReg_contDiffOn_det
-- name    : GlobalTheory.ChernReg.contDiffOn_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:03:07.540189+00:00
-- url     : https://prove2.me/theorems/7534f575-0774-5a1b-bd35-2c50aecd0c40
-- title:
--   Chern Reg: cont Diff On det
-- statement:
--   The Chern Reg construction uses the cont Diff On det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetSmoothOfInvertibleMetric.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetSmoothOfInvertibleMetric.lean#L34-L37

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_8f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetSmoothOfInvertibleMetric
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix
open scoped ContDiff
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ChernReg.contDiffOn_det {M : W → Matrix ι ι ℂ} {t : Set W} (hM : ∀ k l, ContDiffOn ℝ ∞ (fun x => M x k l) t) :
    ContDiffOn ℝ ∞ (fun x => (M x).det) t := by sorry
