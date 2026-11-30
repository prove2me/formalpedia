-- Prove2me | Theorems.hex_d5.hex_87.Thm_GroundTheory_Automorphic_Sobolev_calc_sqrt_sum_sq_eq_norm
-- name    : GroundTheory.Automorphic.Sobolev.calc_sqrt_sum_sq_eq_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:51:20.760182+00:00
-- url     : https://prove2.me/theorems/d5877285-8bb5-4500-a568-732ef5b03e31
-- title:
--   Sobolev: calc sqrt sum sq eq norm
-- statement:
--   The Sobolev construction uses the calc sqrt sum sq eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L195-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L195-L198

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

theorem GroundTheory.Automorphic.Sobolev.calc_sqrt_sum_sq_eq_norm {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Real.sqrt (∑ i, a i ^ 2) = ‖(WithLp.toLp 2 a : EuclideanSpace ℝ ι)‖ := by sorry
