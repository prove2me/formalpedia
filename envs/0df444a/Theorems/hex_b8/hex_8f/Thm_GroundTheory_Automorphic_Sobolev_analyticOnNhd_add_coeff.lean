-- Prove2me | Theorems.hex_b8.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_add_coeff
-- name    : GroundTheory.Automorphic.Sobolev.analyticOnNhd_add_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:46:00.162852+00:00
-- url     : https://prove2.me/theorems/b88f9742-ca0b-49a8-b16e-8d25107a54c6
-- title:
--   Sobolev: analytic On Nhd add coeff
-- statement:
--   The Sobolev construction uses the analytic On Nhd add coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L66-L69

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

theorem GroundTheory.Automorphic.Sobolev.analyticOnNhd_add_coeff {Ω : Set 𝔼} {a b : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ}
    (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) (hb : ∀ k J, AnalyticOnNhd ℝ (b k J) Ω) (k : ℕ)
    (J : Fin k → Fin n) : AnalyticOnNhd ℝ ((a + b) k J) Ω := by sorry
