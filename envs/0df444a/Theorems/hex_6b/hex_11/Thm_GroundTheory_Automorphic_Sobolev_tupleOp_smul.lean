-- Prove2me | Theorems.hex_6b.hex_11.Thm_GroundTheory_Automorphic_Sobolev_tupleOp_smul
-- name    : GroundTheory.Automorphic.Sobolev.tupleOp_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:32:53.961696+00:00
-- url     : https://prove2.me/theorems/6b116dac-0128-4a50-af52-4df5053b8355
-- title:
--   Sobolev: tuple Op smul
-- statement:
--   The Sobolev construction uses the tuple Op smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L39-L41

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

theorem GroundTheory.Automorphic.Sobolev.tupleOp_smul (m : ℕ) (c : ℂ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) (u : 𝔼 → ℂ)
    (x : 𝔼) : tupleOp m (c • a) u x = c * tupleOp m a u x := by sorry
