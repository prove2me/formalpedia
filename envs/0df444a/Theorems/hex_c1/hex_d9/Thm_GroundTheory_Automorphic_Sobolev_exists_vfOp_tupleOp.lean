-- Prove2me | Theorems.hex_c1.hex_d9.Thm_GroundTheory_Automorphic_Sobolev_exists_vfOp_tupleOp
-- name    : GroundTheory.Automorphic.Sobolev.exists_vfOp_tupleOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:45:56.459862+00:00
-- url     : https://prove2.me/theorems/c1d91351-ba8e-4670-ac53-3288e1fda997
-- title:
--   Sobolev: exists vf Op tuple Op
-- statement:
--   The Sobolev construction uses the exists vf Op tuple Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L223-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L223-L250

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

theorem GroundTheory.Automorphic.Sobolev.exists_vfOp_tupleOp {Ω : Set 𝔼} {c : 𝔼 → 𝔼} (hc : AnalyticOnNhd ℝ c Ω) {m : ℕ}
    {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ} (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) :
    ∃ a' : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ, (∀ k J, AnalyticOnNhd ℝ (a' k J) Ω) ∧
      (∀ x ξ : 𝔼, tupleSymbol (m + 1) a' x ξ =
        (∑ j, ((c x j : ℝ) : ℂ) * ((ξ j : ℝ) : ℂ)) * tupleSymbol m a x ξ) ∧
      ∀ u : 𝔼 → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ Ω, vfOp c (tupleOp m a u) x = tupleOp (m + 1) a' u x := by sorry
