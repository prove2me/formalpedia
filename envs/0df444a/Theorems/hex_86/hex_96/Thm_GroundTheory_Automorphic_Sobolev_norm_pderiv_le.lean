-- Prove2me | Theorems.hex_86.hex_96.Thm_GroundTheory_Automorphic_Sobolev_norm_pderiv_le
-- name    : GroundTheory.Automorphic.Sobolev.norm_pderiv_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:01:03.635786+00:00
-- url     : https://prove2.me/theorems/86963689-4199-4ad9-9ce7-bfe7b1dee5a5
-- title:
--   Sobolev: norm pderiv le
-- statement:
--   The Sobolev construction uses the norm pderiv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L189-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L189-L193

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

theorem GroundTheory.Automorphic.Sobolev.norm_pderiv_le (f : 𝔼 → ℂ) (α : Fin n → ℕ) (x : 𝔼) :
    ‖pderiv α f x‖ ≤ ‖iteratedFDeriv ℝ (mabs α) f x‖ := by sorry
