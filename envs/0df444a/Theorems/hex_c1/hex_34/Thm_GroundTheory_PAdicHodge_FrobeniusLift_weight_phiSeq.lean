-- Prove2me | Theorems.hex_c1.hex_34.Thm_GroundTheory_PAdicHodge_FrobeniusLift_weight_phiSeq
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.weight_phiSeq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:29.633593+00:00
-- url     : https://prove2.me/theorems/c13497e2-6e64-5d51-a11c-d4e3e7ecf8f0
-- title:
--   Frobenius Lift: weight phi Seq
-- statement:
--   The Frobenius Lift construction uses the weight phi Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L675-L718
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L675-L718

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}

theorem GroundTheory.PAdicHodge.FrobeniusLift.weight_phiSeq (h1 : F.r₀ ≤ ρ) (h2 : ρ < 1) {f : ℤ → K}
    (hf : ConvergesAt f (ρ ^ F.q)) (hf0 : f ≠ 0) (m : ℤ) :
    (‖F.phiSeq f m‖ * ρ ^ m = gaussNorm f (ρ ^ F.q) ↔
      ∃ n, ‖f n‖ * (ρ ^ F.q) ^ n = gaussNorm f (ρ ^ F.q) ∧ m = (F.q : ℤ) * n) ∧
    ‖F.phiSeq f m‖ * ρ ^ m ≤ gaussNorm f (ρ ^ F.q) := by sorry
