-- Prove2me | Theorems.hex_c1.hex_a8.Thm_GroundTheory_Automorphic_Sobolev_norm_dT_le
-- name    : GroundTheory.Automorphic.Sobolev.norm_dT_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:01:26.902751+00:00
-- url     : https://prove2.me/theorems/c1a825f9-ec03-4d6c-8918-045df28b1212
-- title:
--   Sobolev: norm d T le
-- statement:
--   The Sobolev construction uses the norm d T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L178-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L178-L180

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

theorem GroundTheory.Automorphic.Sobolev.norm_dT_le (f : 𝔼 → ℂ) {k : ℕ} (v : Fin k → 𝔼) (x : 𝔼) :
    ‖dT v f x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ * ∏ l, ‖v l‖ := by sorry
