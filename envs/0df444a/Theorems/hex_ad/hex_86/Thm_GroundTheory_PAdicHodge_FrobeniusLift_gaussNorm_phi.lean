-- Prove2me | Theorems.hex_ad.hex_86.Thm_GroundTheory_PAdicHodge_FrobeniusLift_gaussNorm_phi
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.gaussNorm_phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:13.166353+00:00
-- url     : https://prove2.me/theorems/ad86b8c6-9c8b-51b1-bc01-c1e37d3cfb28
-- title:
--   Frobenius Lift: gauss Norm phi
-- statement:
--   The Frobenius Lift construction uses the gauss Norm phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L827-L831
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L827-L831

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

theorem GroundTheory.PAdicHodge.FrobeniusLift.gaussNorm_phi {f : Robba K} (hf : f ∈ Robba.bounded K) :
    Robba.norm1 (F.phi f) = Robba.norm1 f := by sorry
