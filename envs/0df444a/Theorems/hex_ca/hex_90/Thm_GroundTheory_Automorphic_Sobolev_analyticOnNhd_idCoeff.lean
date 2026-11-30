-- Prove2me | Theorems.hex_ca.hex_90.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_idCoeff
-- name    : GroundTheory.Automorphic.Sobolev.analyticOnNhd_idCoeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:45:52.627627+00:00
-- url     : https://prove2.me/theorems/ca901e2e-2d18-42db-9d82-6762daaf581e
-- title:
--   Sobolev: analytic On Nhd id Coeff
-- statement:
--   The Sobolev construction uses the analytic On Nhd id Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L31-L33

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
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

theorem GroundTheory.Automorphic.Sobolev.analyticOnNhd_idCoeff (k : ℕ) (J : Fin k → Fin n) (s : Set 𝔼) :
    AnalyticOnNhd ℝ (idCoeff k J) s := by sorry
