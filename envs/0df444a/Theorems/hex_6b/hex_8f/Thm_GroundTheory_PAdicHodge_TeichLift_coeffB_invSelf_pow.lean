-- Prove2me | Theorems.hex_6b.hex_8f.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_invSelf_pow
-- name    : GroundTheory.PAdicHodge.TeichLift.coeffB_invSelf_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:34:32.89962+00:00
-- url     : https://prove2.me/theorems/6b8f953f-038d-4fe3-9438-f8e57e301108
-- title:
--   Teich Lift: coeff B inv Self pow
-- statement:
--   The Teich Lift construction uses the coeff B inv Self pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L96-L99

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.coeffB_invSelf_pow (c : ℕ) :
    T.coeffB (IsLocalization.Away.invSelf T.π ^ c) = fun k => T.zcoeff 1 (k + c) := by sorry
