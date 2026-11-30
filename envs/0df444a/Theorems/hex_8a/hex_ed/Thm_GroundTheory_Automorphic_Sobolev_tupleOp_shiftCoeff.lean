-- Prove2me | Theorems.hex_8a.hex_ed.Thm_GroundTheory_Automorphic_Sobolev_tupleOp_shiftCoeff
-- name    : GroundTheory.Automorphic.Sobolev.tupleOp_shiftCoeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:44:53.698004+00:00
-- url     : https://prove2.me/theorems/8aed81e8-15a3-51b1-9090-0ffac8515db3
-- title:
--   Sobolev: tuple Op shift Coeff
-- statement:
--   The Sobolev construction uses the tuple Op shift Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L158-L170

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

theorem GroundTheory.Automorphic.Sobolev.tupleOp_shiftCoeff (c : 𝔼 → 𝔼) (m : ℕ) (a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ)
    (u : 𝔼 → ℂ) (x : 𝔼) :
    tupleOp (m + 1) (shiftCoeff c m a) u x =
      ∑ k ∈ range (m + 1), ∑ j : Fin n, ∑ J : Fin k → Fin n,
        ((c x j : ℝ) : ℂ) * a k J x * pdT (Fin.cons j J) u x := by sorry
