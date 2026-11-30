-- Prove2me | Theorems.hex_4c.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_sum_le
-- name    : GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_sum_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:39.375353+00:00
-- url     : https://prove2.me/theorems/4c2f944e-b174-4cf9-9483-7078bfab2cac
-- title:
--   Sobolev: sqrt sum sq sum le
-- statement:
--   The Sobolev construction uses the sqrt sum sq sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L31-L38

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

theorem GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_sum_le {τ : Type*} (T : Finset τ) (y : τ → ι → ℝ) :
    Real.sqrt (∑ i, (∑ t ∈ T, y t i) ^ 2) ≤ ∑ t ∈ T, Real.sqrt (∑ i, y t i ^ 2) := by sorry
