-- Prove2me | Theorems.hex_70.hex_2c.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_shiftCoeff
-- name    : GroundTheory.Automorphic.Sobolev.analyticOnNhd_shiftCoeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:59:32.17669+00:00
-- url     : https://prove2.me/theorems/702c3610-43a4-41f3-a0fd-e65e08feef8b
-- title:
--   Sobolev: analytic On Nhd shift Coeff
-- statement:
--   The Sobolev construction uses the analytic On Nhd shift Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L185-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L185-L198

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

theorem GroundTheory.Automorphic.Sobolev.analyticOnNhd_shiftCoeff {Ω : Set 𝔼} {c : 𝔼 → 𝔼} (hc : AnalyticOnNhd ℝ c Ω) (m : ℕ)
    {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ} (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) :
    ∀ (k : ℕ) (J : Fin k → Fin n), AnalyticOnNhd ℝ (shiftCoeff c m a k J) Ω
  := by sorry
