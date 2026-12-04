-- Prove2me | Theorems.hex_68.hex_3c.Thm_GroundTheory_PAdicHodge_FrobeniusLift_gaussNorm_phiSeq
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.gaussNorm_phiSeq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:02:45.872373+00:00
-- url     : https://prove2.me/theorems/683c4b06-61e2-532a-8642-8741a834592c
-- title:
--   Frobenius Lift: gauss Norm phi Seq
-- statement:
--   The Frobenius Lift construction uses the gauss Norm phi Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L720-L731
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L720-L731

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

theorem GroundTheory.PAdicHodge.FrobeniusLift.gaussNorm_phiSeq (h1 : F.r₀ ≤ ρ) (h2 : ρ < 1) {f : ℤ → K}
    (hf : ConvergesAt f (ρ ^ F.q)) : gaussNorm (F.phiSeq f) ρ = gaussNorm f (ρ ^ F.q) := by sorry
