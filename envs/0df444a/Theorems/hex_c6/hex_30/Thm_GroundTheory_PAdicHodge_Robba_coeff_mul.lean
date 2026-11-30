-- Prove2me | Theorems.hex_c6.hex_30.Thm_GroundTheory_PAdicHodge_Robba_coeff_mul
-- name    : GroundTheory.PAdicHodge.Robba.coeff_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:12:23.954726+00:00
-- url     : https://prove2.me/theorems/c6306696-f0a7-4bf9-b4b1-834b64ecb9ea
-- title:
--   Robba: coeff mul
-- statement:
--   The Robba construction uses the coeff mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L199-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L199-L199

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

theorem GroundTheory.PAdicHodge.Robba.coeff_mul (f g : Robba K) : (f * g).coeff = cmul f.coeff g.coeff := by sorry
