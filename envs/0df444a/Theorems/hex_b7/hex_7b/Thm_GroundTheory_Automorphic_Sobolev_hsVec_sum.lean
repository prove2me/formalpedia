-- Prove2me | Theorems.hex_b7.hex_7b.Thm_GroundTheory_Automorphic_Sobolev_hsVec_sum
-- name    : GroundTheory.Automorphic.Sobolev.hsVec_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:45:46.714802+00:00
-- url     : https://prove2.me/theorems/b77b8d65-5228-4328-bd54-f8dc0e8940d0
-- title:
--   Sobolev: hs Vec sum
-- statement:
--   The Sobolev construction uses the hs Vec sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L311-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L311-L315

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

theorem GroundTheory.Automorphic.Sobolev.hsVec_sum {ι : Type*} (s : Finset ι) (F : ι → 𝔼 → ℂ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (k : ℕ) (x : 𝔼) :
    hsVec k (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, hsVec k (F i) x := by sorry
