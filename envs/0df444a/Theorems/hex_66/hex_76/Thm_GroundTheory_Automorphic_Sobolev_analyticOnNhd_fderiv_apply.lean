-- Prove2me | Theorems.hex_66.hex_76.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_fderiv_apply
-- name    : GroundTheory.Automorphic.Sobolev.analyticOnNhd_fderiv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:45:29.372993+00:00
-- url     : https://prove2.me/theorems/66766b54-504d-4555-acde-ae98edc638f0
-- title:
--   Sobolev: analytic On Nhd fderiv apply
-- statement:
--   The Sobolev construction uses the analytic On Nhd fderiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L136-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L136-L147

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.analyticOnNhd_fderiv_apply {Ω : Set 𝔼} {f : 𝔼 → ℂ} {c : 𝔼 → 𝔼}
    (hf : AnalyticOnNhd ℝ f Ω) (hc : AnalyticOnNhd ℝ c Ω) :
    AnalyticOnNhd ℝ (fun x => fderiv ℝ f x (c x)) Ω := by sorry
