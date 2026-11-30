-- Prove2me | Theorems.hex_cf.hex_b7.Thm_GroundTheory_Automorphic_Sobolev_hsD_sum_le
-- name    : GroundTheory.Automorphic.Sobolev.hsD_sum_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:51:20.566291+00:00
-- url     : https://prove2.me/theorems/cfb7ddf6-4044-4dd6-a496-ff3e26dad961
-- title:
--   Sobolev: hs D sum le
-- statement:
--   The Sobolev construction uses the hs D sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L331-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L331-L335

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

theorem GroundTheory.Automorphic.Sobolev.hsD_sum_le {ι : Type*} (s : Finset ι) (F : ι → 𝔼 → ℂ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (k : ℕ) (x : 𝔼) :
    hsD k (fun y ↦ ∑ i ∈ s, F i y) x ≤ ∑ i ∈ s, hsD k (F i) x := by sorry
