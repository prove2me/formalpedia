-- Prove2me | Theorems.hex_4e.hex_32.Thm_GlobalTheory_ChernReg_contDiffOn_del_apply
-- name    : GlobalTheory.ChernReg.contDiffOn_del_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:47:20.763695+00:00
-- url     : https://prove2.me/theorems/4e32956b-87fa-5eb2-8826-47d0654107e1
-- title:
--   Chern Reg: cont Diff On del apply
-- statement:
--   The Chern Reg construction uses the cont Diff On del apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetSmoothOfInvertibleMetric.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetSmoothOfInvertibleMetric.lean#L20-L26

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_8f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetSmoothOfInvertibleMetric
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
variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem GlobalTheory.ChernReg.contDiffOn_del_apply {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {p v : W → E} {t : Set W}
    (hp : ContDiffOn ℝ ∞ p t) (hv : ContDiffOn ℝ ∞ v t) (hps : Set.MapsTo p t s) :
    ContDiffOn ℝ ∞ (fun x => GlobalTheory.del f (p x) (v x)) t := by sorry
