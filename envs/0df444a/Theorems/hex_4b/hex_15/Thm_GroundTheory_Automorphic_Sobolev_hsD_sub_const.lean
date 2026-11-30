-- Prove2me | Theorems.hex_4b.hex_15.Thm_GroundTheory_Automorphic_Sobolev_hsD_sub_const
-- name    : GroundTheory.Automorphic.Sobolev.hsD_sub_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:45:57.312399+00:00
-- url     : https://prove2.me/theorems/4b156bd9-3e48-468a-9b38-e6b74a607a8e
-- title:
--   Sobolev: hs D sub const
-- statement:
--   The Sobolev construction uses the hs D sub const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L91-L96

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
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
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.hsD_sub_const {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) {k : ℕ} (hk : 0 < k)
    (x : 𝔼) : hsD k (fun y ↦ f y - c) x = hsD k f x := by sorry
