-- Prove2me | Theorems.hex_8c.hex_c3.Thm_GroundTheory_PAdicHodge_FrobeniusLift_phi_const
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.phi_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:01:33.133603+00:00
-- url     : https://prove2.me/theorems/8cc38c90-c010-57cc-bea5-ed654e3a132c
-- title:
--   Frobenius Lift: phi const
-- statement:
--   The Frobenius Lift construction uses the phi const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L620-L621
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L620-L621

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

theorem GroundTheory.PAdicHodge.FrobeniusLift.phi_const (c : K) : F.phi (Robba.single 0 c) = Robba.single 0 (F.σ c) := by sorry
