-- Prove2me | Theorems.hex_d6.hex_8b.Thm_GroundTheory_Automorphic_Sobolev_dT_congr_of_eventuallyEq
-- name    : GroundTheory.Automorphic.Sobolev.dT_congr_of_eventuallyEq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:59:57.173491+00:00
-- url     : https://prove2.me/theorems/d68b38bc-4d7d-550c-8310-024e571e9361
-- title:
--   Sobolev: d T congr of eventually Eq
-- statement:
--   The Sobolev construction uses the d T congr of eventually Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L170-L172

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

theorem GroundTheory.Automorphic.Sobolev.dT_congr_of_eventuallyEq {f g : 𝔼 → ℂ} {x : 𝔼} (h : f =ᶠ[nhds x] g) {k : ℕ}
    (v : Fin k → 𝔼) : dT v f x = dT v g x := by sorry
