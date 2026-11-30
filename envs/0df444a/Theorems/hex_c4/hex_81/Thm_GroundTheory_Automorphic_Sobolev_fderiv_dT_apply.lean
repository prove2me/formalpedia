-- Prove2me | Theorems.hex_c4.hex_81.Thm_GroundTheory_Automorphic_Sobolev_fderiv_dT_apply
-- name    : GroundTheory.Automorphic.Sobolev.fderiv_dT_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:45:59.282869+00:00
-- url     : https://prove2.me/theorems/c4810eb4-f834-4b0a-b70f-c0effae1aa81
-- title:
--   Sobolev: fderiv d T apply
-- statement:
--   The Sobolev construction uses the fderiv d T apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L117-L119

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

theorem GroundTheory.Automorphic.Sobolev.fderiv_dT_apply {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (w : Fin k → 𝔼) (a x : 𝔼) :
    fderiv ℝ (dT w f) x a = dT w (fun y ↦ fderiv ℝ f y a) x := by sorry
