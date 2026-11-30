-- Prove2me | Theorems.hex_74.hex_94.Thm_GroundTheory_Automorphic_Sobolev_tupleSymbol_raiseCoeff_of_lt
-- name    : GroundTheory.Automorphic.Sobolev.tupleSymbol_raiseCoeff_of_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:29:24.222242+00:00
-- url     : https://prove2.me/theorems/7494e655-9907-43b8-bfd7-32a40310bd5c
-- title:
--   Sobolev: tuple Symbol raise Coeff of lt
-- statement:
--   The Sobolev construction uses the tuple Symbol raise Coeff of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L105-L108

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

theorem GroundTheory.Automorphic.Sobolev.tupleSymbol_raiseCoeff_of_lt {m m' : ℕ} (h : m < m')
    (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) (x ξ : 𝔼) :
    tupleSymbol m' (raiseCoeff m a) x ξ = 0 := by sorry
