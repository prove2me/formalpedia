-- Prove2me | Theorems.hex_65.hex_85.Thm_GroundTheory_Automorphic_Sobolev_hsD_mul_le
-- name    : GroundTheory.Automorphic.Sobolev.hsD_mul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:19:36.5091+00:00
-- url     : https://prove2.me/theorems/6585f39b-9313-41aa-a0eb-e9bb028860db
-- title:
--   Sobolev: hs D mul le
-- statement:
--   The Sobolev construction uses the hs D mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L27-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L27-L89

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

theorem GroundTheory.Automorphic.Sobolev.hsD_mul_le (k : ℕ) : ∀ {f g : 𝔼 → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ x : 𝔼,
    hsD k (fun y ↦ f y * g y) x ≤
      ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by sorry
