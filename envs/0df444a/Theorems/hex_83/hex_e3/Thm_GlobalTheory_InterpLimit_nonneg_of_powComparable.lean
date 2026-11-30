-- Prove2me | Theorems.hex_83.hex_e3.Thm_GlobalTheory_InterpLimit_nonneg_of_powComparable
-- name    : GlobalTheory.InterpLimit.nonneg_of_powComparable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:30.70248+00:00
-- url     : https://prove2.me/theorems/83e37ca9-fe93-5f7a-9840-af6e3a49daf0
-- title:
--   Interp Limit: nonneg of pow Comparable
-- statement:
--   The Interp Limit construction uses the nonneg of pow Comparable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationUniformLimit.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffInterpolationUniformLimit.lean#L50-L64

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBoundStatement
import Definitions.hex_e4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpLimit

theorem GlobalTheory.InterpLimit.nonneg_of_powComparable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r : (ι → ℂ) → ℝ} {C : ℝ}
    (h₀ : IsPosFrame U H₀) (hr : ∀ z ∈ U, Real.exp 1 ≤ r z) (hc : PowComparable U r C H₀ H)
    {z : ι → ℂ} (hz : z ∈ U) (a : n) : 0 ≤ C := by sorry
