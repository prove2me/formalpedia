-- Prove2me | Theorems.hex_91.hex_27.Thm_GroundTheory_Automorphic_Sobolev_hsD_le_norm_iteratedFDeriv
-- name    : GroundTheory.Automorphic.Sobolev.hsD_le_norm_iteratedFDeriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:51.938146+00:00
-- url     : https://prove2.me/theorems/91270e3e-5e55-4aaa-a10a-37c2c423da93
-- title:
--   Sobolev: hs D le norm iterated FDeriv
-- statement:
--   The Sobolev construction uses the hs D le norm iterated FDeriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L235-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L235-L257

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

theorem GroundTheory.Automorphic.Sobolev.hsD_le_norm_iteratedFDeriv (k : ℕ) (f : 𝔼 → ℂ) (x : 𝔼) :
    hsD k f x ≤ (n : ℝ) ^ k * ‖iteratedFDeriv ℝ k f x‖ := by sorry
