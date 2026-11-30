-- Prove2me | Theorems.hex_6f.hex_8b.Thm_GroundTheory_Automorphic_Sobolev_contDiff_fderiv_apply
-- name    : GroundTheory.Automorphic.Sobolev.contDiff_fderiv_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:01:29.851644+00:00
-- url     : https://prove2.me/theorems/6f8b3a41-d4e1-4237-a206-e1d51f8f014f
-- title:
--   Sobolev: cont Diff fderiv apply
-- statement:
--   The Sobolev construction uses the cont Diff fderiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L28-L30

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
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
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.contDiff_fderiv_apply {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (a : 𝔼) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x a) := by sorry
