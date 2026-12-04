-- Prove2me | Theorems.hex_82.hex_dc.Thm_GroundTheory_PAdicHodge_TeichLift_isBezout_robbaTilde
-- name    : GroundTheory.PAdicHodge.TeichLift.isBezout_robbaTilde
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:00.573679+00:00
-- url     : https://prove2.me/theorems/82dc6c7b-c2a9-50d1-b1ba-1cbd1d00b17a
-- title:
--   Teich Lift: is Bezout robba Tilde
-- statement:
--   The Teich Lift construction uses the is Bezout robba Tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaBezout.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaBezout.lean#L19-L19

import Mathlib
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
import Definitions.hex_ef.hex_71.Def_GroundTheory_PAdicHodge_ExtRobba
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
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
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  [IsAlgClosed L] [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.isBezout_robbaTilde : IsBezout T.RobbaTilde := by sorry
