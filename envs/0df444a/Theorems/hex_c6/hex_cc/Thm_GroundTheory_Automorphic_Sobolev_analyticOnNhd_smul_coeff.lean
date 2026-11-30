-- Prove2me | Theorems.hex_c6.hex_cc.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_smul_coeff
-- name    : GroundTheory.Automorphic.Sobolev.analyticOnNhd_smul_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:45:08.110448+00:00
-- url     : https://prove2.me/theorems/c6cc1e84-dd5a-4d6d-b35d-69a302974797
-- title:
--   Sobolev: analytic On Nhd smul coeff
-- statement:
--   The Sobolev construction uses the analytic On Nhd smul coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L71-L76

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

theorem GroundTheory.Automorphic.Sobolev.analyticOnNhd_smul_coeff {Ω : Set 𝔼} (c : ℂ) {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ}
    (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) (k : ℕ) (J : Fin k → Fin n) :
    AnalyticOnNhd ℝ ((c • a) k J) Ω := by sorry
