-- Prove2me | Theorems.hex_83.hex_7f.Thm_GroundTheory_Automorphic_Sobolev_prod_eq_mpow
-- name    : GroundTheory.Automorphic.Sobolev.prod_eq_mpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:44:58.046677+00:00
-- url     : https://prove2.me/theorems/837f980c-f793-500f-803d-868e92ebc8cf
-- title:
--   Sobolev: prod eq mpow
-- statement:
--   The Sobolev construction uses the prod eq mpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L328-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L328-L340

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

theorem GroundTheory.Automorphic.Sobolev.prod_eq_mpow {k : ℕ} (J : Fin k → Fin n) (ξ : 𝔼) :
    ∏ l, ((ξ (J l) : ℝ) : ℂ) = ((mpow (tupleCount J) ξ : ℝ) : ℂ) := by sorry
