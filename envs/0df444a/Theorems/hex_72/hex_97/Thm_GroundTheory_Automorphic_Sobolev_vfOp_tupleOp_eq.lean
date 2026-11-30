-- Prove2me | Theorems.hex_72.hex_97.Thm_GroundTheory_Automorphic_Sobolev_vfOp_tupleOp_eq
-- name    : GroundTheory.Automorphic.Sobolev.vfOp_tupleOp_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:45:35.14868+00:00
-- url     : https://prove2.me/theorems/72971991-4070-4586-85c3-3fe074a487c1
-- title:
--   Sobolev: vf Op tuple Op eq
-- statement:
--   The Sobolev construction uses the vf Op tuple Op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L200-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L200-L221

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

theorem GroundTheory.Automorphic.Sobolev.vfOp_tupleOp_eq {Ω : Set 𝔼} {c : 𝔼 → 𝔼} {m : ℕ}
    {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ} (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω)
    {u : 𝔼 → ℂ} (hu : ContDiff ℝ ∞ u) {x : 𝔼} (hx : x ∈ Ω) :
    vfOp c (tupleOp m a u) x = ∑ k ∈ range (m + 1), ∑ J : Fin k → Fin n,
      (fderiv ℝ (a k J) x (c x) * pdT J u x +
        a k J x * ∑ j : Fin n, ((c x j : ℝ) : ℂ) * pdT (Fin.cons j J) u x) := by sorry
