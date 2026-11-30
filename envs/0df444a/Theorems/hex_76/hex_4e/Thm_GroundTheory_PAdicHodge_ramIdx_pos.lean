-- Prove2me | Theorems.hex_76.hex_4e.Thm_GroundTheory_PAdicHodge_ramIdx_pos
-- name    : GroundTheory.PAdicHodge.ramIdx_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:57:02.603746+00:00
-- url     : https://prove2.me/theorems/764e84be-88bf-4c98-884d-825a857810f7
-- title:
--   PAdic Hodge: ram Idx pos
-- statement:
--   The PAdic Hodge construction uses the ram Idx pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L211-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L211-L216

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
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
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsDiscreteValuationRing (normInteger K)]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
variable [CharZero K]
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)

theorem GroundTheory.PAdicHodge.ramIdx_pos : 0 < ramIdx p hϖ := by sorry
