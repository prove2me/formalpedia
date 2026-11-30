-- Prove2me | Theorems.hex_95.hex_75.Thm_GroundTheory_PAdicHodge_Robba_coeff_single_mul
-- name    : GroundTheory.PAdicHodge.Robba.coeff_single_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:21:07.946279+00:00
-- url     : https://prove2.me/theorems/95751cd3-9f69-4be6-810b-f37832936eaf
-- title:
--   Robba: coeff single mul
-- statement:
--   The Robba construction uses the coeff single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L421-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L421-L423

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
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
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.coeff_single_mul (k : ℤ) (c : K) (f : Robba K) :
    (single k c * f).coeff = fun n => c * f.coeff (n - k) := by sorry
