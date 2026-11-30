-- Prove2me | Theorems.hex_9c.hex_8b.Thm_GroundTheory_PAdicHodge_TeichLift_IsUnitTerm_convAll
-- name    : GroundTheory.PAdicHodge.TeichLift.IsUnitTerm.convAll
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:49:05.720131+00:00
-- url     : https://prove2.me/theorems/9c8bf4bc-7009-5c7c-92c1-f641cf0094fc
-- title:
--   Is Unit Term: conv All
-- statement:
--   The Is Unit Term construction uses the conv All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L155-L157

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem GroundTheory.PAdicHodge.TeichLift.IsUnitTerm.convAll {P : T.B} {i : ℤ} (h : T.IsUnitTerm P i) : T.ConvAll P := by sorry
