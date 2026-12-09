-- Prove2me | Theorems.hex_63.hex_c5.Thm_GlobalTheory_ChernReg_contDiffOn_inv_apply
-- name    : GlobalTheory.ChernReg.contDiffOn_inv_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:09:31.859591+00:00
-- url     : https://prove2.me/theorems/63c5e4d9-95fd-56f9-bc11-800283dc65d0
-- title:
--   Chern Reg: cont Diff On inv apply
-- statement:
--   The Chern Reg construction uses the cont Diff On inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetSmoothOfInvertibleMetric.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetSmoothOfInvertibleMetric.lean#L39-L46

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

theorem GlobalTheory.ChernReg.contDiffOn_inv_apply {M : W → Matrix ι ι ℂ} {t : Set W} (hM : ∀ k l, ContDiffOn ℝ ∞ (fun x => M x k l) t)
    (hu : ∀ x ∈ t, IsUnit (M x).det) (k l : ι) : ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ k l) t := by sorry
