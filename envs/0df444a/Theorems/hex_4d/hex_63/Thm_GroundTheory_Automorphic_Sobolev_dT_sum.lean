-- Prove2me | Theorems.hex_4d.hex_63.Thm_GroundTheory_Automorphic_Sobolev_dT_sum
-- name    : GroundTheory.Automorphic.Sobolev.dT_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:00:37.757889+00:00
-- url     : https://prove2.me/theorems/4d63b6a4-64a0-5e57-93c2-96d1ddc6e51e
-- title:
--   Sobolev: d T sum
-- statement:
--   The Sobolev construction uses the d T sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L160-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L160-L168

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

theorem GroundTheory.Automorphic.Sobolev.dT_sum {ι : Type*} (s : Finset ι) (F : ι → 𝔼 → ℂ) (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i))
    {k : ℕ} (v : Fin k → 𝔼) :
    dT v (fun y ↦ ∑ i ∈ s, F i y) = fun x ↦ ∑ i ∈ s, dT v (F i) x := by sorry
