-- Prove2me | Theorems.hex_c2.hex_ae.Thm_GroundTheory_Automorphic_Sobolev_tupleSymbol_add
-- name    : GroundTheory.Automorphic.Sobolev.tupleSymbol_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:51:36.930815+00:00
-- url     : https://prove2.me/theorems/c2ae5b09-253b-5d9a-8135-150b91e6e4b0
-- title:
--   Sobolev: tuple Symbol add
-- statement:
--   The Sobolev construction uses the tuple Symbol add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L52-L54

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

theorem GroundTheory.Automorphic.Sobolev.tupleSymbol_add (m : ℕ) (a b : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) (x ξ : 𝔼) :
    tupleSymbol m (a + b) x ξ = tupleSymbol m a x ξ + tupleSymbol m b x ξ := by sorry
