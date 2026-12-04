-- Prove2me | Theorems.hex_65.hex_12.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coeff_phi
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.coeff_phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:09:23.448539+00:00
-- url     : https://prove2.me/theorems/651218da-377d-471f-99f1-df7fb8d3333d
-- title:
--   Frobenius Lift: coeff phi
-- statement:
--   The Frobenius Lift construction uses the coeff phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L612-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L612-L612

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

theorem GroundTheory.PAdicHodge.FrobeniusLift.coeff_phi (f : Robba K) : (F.phi f).coeff = F.phiSeq f.coeff := by sorry
