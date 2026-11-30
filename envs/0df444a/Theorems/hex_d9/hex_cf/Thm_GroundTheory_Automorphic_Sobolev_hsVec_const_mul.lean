-- Prove2me | Theorems.hex_d9.hex_cf.Thm_GroundTheory_Automorphic_Sobolev_hsVec_const_mul
-- name    : GroundTheory.Automorphic.Sobolev.hsVec_const_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:46:03.382068+00:00
-- url     : https://prove2.me/theorems/d9cfc216-b95c-4754-8216-ea00102c7cfc
-- title:
--   Sobolev: hs Vec const mul
-- statement:
--   The Sobolev construction uses the hs Vec const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L306-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L306-L309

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

theorem GroundTheory.Automorphic.Sobolev.hsVec_const_mul {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (k : ℕ) (x : 𝔼) :
    hsVec k (fun y ↦ c * f y) x = c • hsVec k f x := by sorry
