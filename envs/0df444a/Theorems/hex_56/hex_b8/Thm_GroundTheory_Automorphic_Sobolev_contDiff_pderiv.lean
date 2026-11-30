-- Prove2me | Theorems.hex_56.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pderiv
-- name    : GroundTheory.Automorphic.Sobolev.contDiff_pderiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:00:40.582474+00:00
-- url     : https://prove2.me/theorems/56b80ce9-2892-46e4-ba7c-dc5694a55cb3
-- title:
--   Sobolev: cont Diff pderiv
-- statement:
--   The Sobolev construction uses the cont Diff pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L37-L39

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

theorem GroundTheory.Automorphic.Sobolev.contDiff_pderiv {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) :
    ContDiff ℝ ∞ (pderiv α f) := by sorry
