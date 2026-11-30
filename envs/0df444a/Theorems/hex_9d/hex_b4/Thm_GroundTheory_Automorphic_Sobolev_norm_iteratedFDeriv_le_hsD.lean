-- Prove2me | Theorems.hex_9d.hex_b4.Thm_GroundTheory_Automorphic_Sobolev_norm_iteratedFDeriv_le_hsD
-- name    : GroundTheory.Automorphic.Sobolev.norm_iteratedFDeriv_le_hsD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:00:38.610841+00:00
-- url     : https://prove2.me/theorems/9db4ae46-44b8-4aa6-a141-c69c56546d19
-- title:
--   Sobolev: norm iterated FDeriv le hs D
-- statement:
--   The Sobolev construction uses the norm iterated FDeriv le hs D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L231-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L231-L233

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

theorem GroundTheory.Automorphic.Sobolev.norm_iteratedFDeriv_le_hsD (k : ℕ) (f : 𝔼 → ℂ) (x : 𝔼) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ hsD k f x := by sorry
