-- Prove2me | Theorems.hex_c5.hex_48.Thm_P2M_GroundTheory_Automorphic_Sobolev_hsD_mul_le__ff743e1f373e
-- name    : P2M_GroundTheory_Automorphic_Sobolev_hsD_mul_le__ff743e1f373e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:06:21.892635+00:00
-- url     : https://prove2.me/theorems/c5481461-6acc-411d-ba9f-4a7225347de6
-- title:
--   P2 M Ground Theory Automorphic Sobolev hs D mul le  ff743e1f373e: P2 M Ground Theory Automorphic Sobolev hs D mul le  ff743e1f373e
-- statement:
--   The P2 M Ground Theory Automorphic Sobolev hs D mul le  ff743e1f373e construction uses the P2 M Ground Theory Automorphic Sobolev hs D mul le  ff743e1f373e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L130-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SqrtSumPdTMulSubLe.lean#L130-L142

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

theorem P2M_GroundTheory_Automorphic_Sobolev_hsD_mul_le__ff743e1f373e {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : 𝔼) :
    hsD k (fun y ↦ f y * g y) x ≤ ‖f x‖ * hsD k g x +
      ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by sorry

alias «GroundTheory».«Automorphic».«Sobolev».«hsD_mul_le'» := P2M_GroundTheory_Automorphic_Sobolev_hsD_mul_le__ff743e1f373e
