-- Prove2me | Theorems.hex_83.hex_98.Thm_GroundTheory_PAdicHodge_FrobeniusLift_phi_single
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.phi_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:29.623149+00:00
-- url     : https://prove2.me/theorems/83982d07-5dc0-50bd-ad41-3d5b2f073c5f
-- title:
--   Frobenius Lift: phi single
-- statement:
--   The Frobenius Lift construction uses the phi single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L614-L618
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L614-L618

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

theorem GroundTheory.PAdicHodge.FrobeniusLift.phi_single (k : ℤ) (c : K) :
    F.phi (Robba.single k c) = Robba.single 0 (F.σ c) * ((F.uu ^ k : (Robba K)ˣ) : Robba K) := by sorry
