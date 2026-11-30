-- Prove2me | Theorems.hex_79.hex_73.Thm_GroundTheory_Automorphic_Sobolev_dT_snoc
-- name    : GroundTheory.Automorphic.Sobolev.dT_snoc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:01:38.533653+00:00
-- url     : https://prove2.me/theorems/79730fb5-e544-47e8-ad51-5d81f4908654
-- title:
--   Sobolev: d T snoc
-- statement:
--   The Sobolev construction uses the d T snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L49-L58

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

theorem GroundTheory.Automorphic.Sobolev.dT_snoc {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (v : Fin k → 𝔼) (a : 𝔼) :
    dT (Fin.snoc v a) f = dT v (fun x ↦ fderiv ℝ f x a) := by sorry
