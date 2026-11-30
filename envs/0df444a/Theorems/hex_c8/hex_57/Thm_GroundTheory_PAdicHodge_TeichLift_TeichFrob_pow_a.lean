-- Prove2me | Theorems.hex_c8.hex_57.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_a
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.pow_a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:50:59.747349+00:00
-- url     : https://prove2.me/theorems/c8571410-0a06-55ea-af07-56b3eae20c1f
-- title:
--   Teich Frob: pow a
-- statement:
--   The Teich Frob construction uses the pow a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichPow.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichPow.lean#L66-L69

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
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
open GroundTheory.PAdicHodge.TeichLift
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F G : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.pow_a (d : ℕ) : (F.pow d).a = F.a * d := by sorry
