-- Prove2me | Theorems.hex_98.hex_d1.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_pdT_mul_sub_le
-- name    : GroundTheory.Automorphic.Sobolev.sqrt_sum_pdT_mul_sub_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:15.379605+00:00
-- url     : https://prove2.me/theorems/98d1575a-839d-433c-af0c-79b1b53887ec
-- title:
--   Sobolev: sqrt sum pd T mul sub le
-- statement:
--   The Sobolev construction uses the sqrt sum pd T mul sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L157-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L157-L166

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

theorem GroundTheory.Automorphic.Sobolev.sqrt_sum_pdT_mul_sub_le {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (x : 𝔼) :
    Real.sqrt (∑ I : Fin k → Fin n, ‖pdT I (fun y ↦ f y * g y) x - f x * pdT I g x‖ ^ 2) ≤
      ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by sorry
