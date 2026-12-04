-- Prove2me | Theorems.hex_c9.hex_53.Thm_GroundTheory_PAdicHodge_Robba_convergesAt_neg
-- name    : GroundTheory.PAdicHodge.Robba.convergesAt_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:01:32.979575+00:00
-- url     : https://prove2.me/theorems/c953958b-3fe6-59f1-bc3e-321fdf8ad0ff
-- title:
--   Robba: converges At neg
-- statement:
--   The Robba construction uses the converges At neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L94-L94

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
open GroundTheory.PAdicHodge.Robba
variable {f g : Robba K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Robba.convergesAt_neg (hf : ConvergesAt f.coeff ρ) : ConvergesAt (-f).coeff ρ := by sorry
