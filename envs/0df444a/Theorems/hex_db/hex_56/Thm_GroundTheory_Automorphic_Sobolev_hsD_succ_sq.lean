-- Prove2me | Theorems.hex_db.hex_56.Thm_GroundTheory_Automorphic_Sobolev_hsD_succ_sq
-- name    : GroundTheory.Automorphic.Sobolev.hsD_succ_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:01:37.455697+00:00
-- url     : https://prove2.me/theorems/db564fe1-c52f-4f0e-922a-1b84fbe38705
-- title:
--   Sobolev: hs D succ sq
-- statement:
--   The Sobolev construction uses the hs D succ sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L264-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L264-L269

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

theorem GroundTheory.Automorphic.Sobolev.hsD_succ_sq {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : 𝔼) :
    hsD (k + 1) f x ^ 2 = ∑ i, hsD k (pd i f) x ^ 2 := by sorry
