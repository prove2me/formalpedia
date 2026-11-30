-- Prove2me | Theorems.hex_b2.hex_63.Thm_GroundTheory_Automorphic_Sobolev_tupleOp_raiseCoeff
-- name    : GroundTheory.Automorphic.Sobolev.tupleOp_raiseCoeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:20:53.99752+00:00
-- url     : https://prove2.me/theorems/b263cfb7-4ba1-446b-ad5c-5d4e1f5b65c7
-- title:
--   Sobolev: tuple Op raise Coeff
-- statement:
--   The Sobolev construction uses the tuple Op raise Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L90-L99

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

theorem GroundTheory.Automorphic.Sobolev.tupleOp_raiseCoeff {m m' : ℕ} (h : m ≤ m') (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ)
    (u : 𝔼 → ℂ) (x : 𝔼) : tupleOp m' (raiseCoeff m a) u x = tupleOp m a u x := by sorry
