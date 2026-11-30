-- Prove2me | Theorems.hex_5a.hex_ba.Thm_GroundTheory_PAdicHodge_ExtRobba_teichmuller_mem_wittInt
-- name    : GroundTheory.PAdicHodge.ExtRobba.teichmuller_mem_wittInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:32:02.197367+00:00
-- url     : https://prove2.me/theorems/5abab248-d76a-40ff-9bb9-a189ad1c2164
-- title:
--   Ext Robba: teichmuller mem witt Int
-- statement:
--   The Ext Robba construction uses the teichmuller mem witt Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L31-L36

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

theorem GroundTheory.PAdicHodge.ExtRobba.teichmuller_mem_wittInt {a : L} (ha : ‖a‖ ≤ 1) : teichmuller p a ∈ wittInt p := by sorry
