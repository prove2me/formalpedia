-- Prove2me | Theorems.hex_79.hex_69.Thm_GlobalTheory_FlatHessian_dholo_dbar_log_metric
-- name    : GlobalTheory.FlatHessian.dholo_dbar_log_metric
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:51.596822+00:00
-- url     : https://prove2.me/theorems/7969918d-4a44-4cd3-9dda-309c15b6e7b2
-- title:
--   Flat Hessian: dholo dbar log metric
-- statement:
--   The Flat Hessian construction uses the dholo dbar log metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatChernLogHessian.lean#L34-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatChernLogHessian.lean#L34-L71

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_da.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureFormVerticalRiemannStatement
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogVerticalStatement
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivativeStatement
import Definitions.hex_87.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatHessian

theorem GlobalTheory.FlatHessian.dholo_dbar_log_metric : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ} (hτ : IsPeriodMap B τ)
    (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P) (hc : ChernIsFlat B τ h)
    {b : E} (hb : b ∈ B) (z : Fin g → ℂ) (a c : Fin g),
    d10 (fun z' => d01 (fun z'' => (Real.log (h (b, z'')) : ℂ)) z' (ev c)) z (ev a) =
      -(π : ℂ) * (imPart τ b)⁻¹ a c := by sorry
