-- Prove2me | Theorems.hex_c3.hex_e4.Thm_GlobalTheory_FuncEqSmooth_contDiff_of_func_eq
-- name    : GlobalTheory.FuncEqSmooth.contDiff_of_func_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:04:46.284573+00:00
-- url     : https://prove2.me/theorems/c3e4be46-0dcf-51c7-9385-1fd68b953af7
-- title:
--   Func Eq Smooth: cont Diff of func eq
-- statement:
--   The Func Eq Smooth construction uses the cont Diff of func eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffOfContinuousQuasiMultiplicativeSmoothDef.lean#L9-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffOfContinuousQuasiMultiplicativeSmoothDef.lean#L9-L193

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffOfContinuousQuasiMultiplicativeSmoothDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open Metric Set Filter Topology Convolution
open GlobalTheory GlobalTheory.FuncEqSmooth

theorem GlobalTheory.FuncEqSmooth.contDiff_of_func_eq (c : ℝ → ℂ) (E : ℝ → ℝ → ℂ) (U : Set (ℝ × ℝ)) (hc : Continuous c)
    (hc0 : c 0 ≠ 0) (hU : IsOpen U) (hUs : ∀ s, (s, 0) ∈ U)
    (hE : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => E p.1 p.2) U)
    (hfe : ∀ p ∈ U, c (p.1 + p.2) = c p.1 * c p.2 * E p.1 p.2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c := by sorry
