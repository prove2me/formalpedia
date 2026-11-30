-- Prove2me | Theorems.hex_7d.hex_d5.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_eq_norm
-- name    : GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_eq_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:15.586947+00:00
-- url     : https://prove2.me/theorems/7dd50f14-0d0a-4b77-b851-34119107c94b
-- title:
--   Sobolev: sqrt sum sq eq norm
-- statement:
--   The Sobolev construction uses the sqrt sum sq eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L15-L20

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_eq_norm (x : ι → ℝ) :
    Real.sqrt (∑ i, x i ^ 2) = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by sorry
